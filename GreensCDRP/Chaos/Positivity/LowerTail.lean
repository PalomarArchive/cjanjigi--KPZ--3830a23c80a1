module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Positivity.PolymerLowerTail
import GreensCDRP.Chaos.Positivity.PolymerExponentialLimit
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.WalshChaos.PointwiseChaosSum
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Lower tails of normalized chaos sums

Gaussian concentration gives uniform lower-tail bounds, including duration zero, for the
negative-moment argument in `lem:mombd`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- Uniform endpoint lower tails for the literal normalized chaos sum, with duration zero
included. Source: `lem:mombd`. -/
theorem normalized_chaos_lower_tail :
    ∀ B T : ℝ, 0 < B → 0 < T → ∃ a b : ℝ, a ∈ Set.Ioc 0 1 ∧ 0 < b ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ (s y t x β : ℝ) (V : Lp ℝ 2 P),
      s ≤ t → t - s ≤ T → |β| ≤ B →
      HasChaosSeriesSum P I β
        (fun k r => rhoK k s y t x r / heat (t - s) (x - y)) V →
      ∀ z : ℝ, 0 < z →
        P {ω | 1 + V ω < a * Real.exp (-b * z)} ≤
          ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := by
  intro B T hB hT
  obtain ⟨a, b, ha, hb, htail⟩ := polymerPartition_lower_tail.{u} B T hB hT
  refine ⟨a, b, ha, hb, ?_⟩
  intro Ω _ P W hW I hI s y t x β V hst hdur hβ hV z hz
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- the bound at the root, for one fixed positive duration
  have hroot : ∀ (τ : ℝ) (V₀ : Lp ℝ 2 P), 0 < τ → τ ≤ T →
      HasChaosSeriesSum P I β (fun k q => rhoK k 0 0 τ 0 q / heat τ 0) V₀ →
      P {ω | 1 + V₀ ω < a * Real.exp (-b * z)} ≤ ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := by
    intro τ V₀ hτ hτT hV₀
    have hlim := tendsto_polymerPartition_L2.{u} Ω P W hW I hI τ β V₀ hτ hV₀
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      hlim).exists_seq_tendsto_ae
    let A : ℕ → Set Ω := fun m => ⋂ k ≥ m,
      {ω | polymerPartition (ns k) (polymerCoupling (ns k) τ β)
        (fun j => W (polymerCellLp (ns k) τ j) ω) < a * Real.exp (-b * z)}
    have hsub : {ω | 1 + V₀ ω < a * Real.exp (-b * z)} ≤ᵐ[P] ⋃ m, A m := by
      filter_upwards [hae] with ω hω hlt
      have hev := hω (Iio_mem_nhds hlt)
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hev
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_iInter₂.mpr fun k hk => hm k hk⟩
    have hmono : Monotone A := by
      intro m m' hmm' ω hω
      simp only [A, Set.mem_iInter] at hω ⊢
      exact fun k hk => hω k (hmm'.trans hk)
    calc P {ω | 1 + V₀ ω < a * Real.exp (-b * z)} ≤ P (⋃ m, A m) := measure_mono_ae hsub
      _ = ⨆ m, P (A m) := hmono.measure_iUnion
      _ ≤ _ := iSup_le fun m => (measure_mono (Set.iInter₂_subset m le_rfl)).trans
          (htail Ω P W hW (ns m) τ β hτ hτT hβ z hz)
  rcases hst.lt_or_eq with hlt | heq
  · -- transport the endpoint to the root (law_L6)
    obtain ⟨V₀, _, hV₀, _⟩ := exists_pointwise_normalized_chaos_noise_version P W hW I hI
      0 0 (t - s) 0 β (by linarith)
    have hV₀' : HasChaosSeriesSum P I β
        (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0) V₀ := by
      simpa only [sub_zero] using hV₀
    have hid := normalized_chaos_root_identDistrib P W I s y t x β V V₀ hW (fun k _ => hI k)
      hlt hV hV₀'
    have e : P {ω | 1 + V ω < a * Real.exp (-b * z)} =
        P {ω | 1 + V₀ ω < a * Real.exp (-b * z)} :=
      hid.measure_mem_eq (s := Set.Iio (a * Real.exp (-b * z))) measurableSet_Iio
    rw [e]
    exact hroot (t - s) V₀ (by linarith) hdur hV₀'
  · -- duration zero: the event is null because a ≤ 1 < exp (b z)
    subst heq
    have h0 : V = 0 := hasChaosSeriesSum_unique P I β _ _ _ hV
      (hasChaosSeriesSum_normalized_diagonal P I s y x β)
    have hc1 : a * Real.exp (-b * z) < 1 := by
      have he : Real.exp (-b * z) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith [ha.1, ha.2, Real.exp_pos (-b * z)]
    have hnull : P {ω | 1 + V ω < a * Real.exp (-b * z)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have hc : (V : Ω → ℝ) =ᵐ[P] (0 : Lp ℝ 2 P) := by rw [h0]
      filter_upwards [hc, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      simp only [not_lt, h1, h2, Pi.zero_apply, add_zero]
      exact hc1.le
    rw [hnull]
    exact zero_le

end GreensCDRP

end
