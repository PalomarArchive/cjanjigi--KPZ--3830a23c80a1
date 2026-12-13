module

public import GreensCDRP.Polymer.PairDensityMoment
public import GreensCDRP.Bridge.Provider.FiniteDimCenteredPair
public import GreensCDRP.Bridge.Provider.FiniteDimIncrementMoment
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical ENNReal NNReal
universe u

/-! Centered finite-grid moment estimate from `eq:Q2pt`. -/

/-- The centered estimate following `eq:Q2pt` uses finite-pair centering and
the zero-endpoint affine increment bound of `lem:BBest`. -/
theorem p2pFiniteDim_centered_increment_moment_le_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B γ : ℝ, 1 < T → 1 < B → 1 < γ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
          τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
        ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
          ∃ hden hstep,
            let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
            let s := τ 0
            let t := τ (Fin.last (k + 1))
            let mean := fun u : ℝ => (t - u) / (t - s) * y + (u - s) / (t - s) * x
            ∀ (i j : Fin (k + 2)), i < j →
              let z := fun (w : Fin k → ℝ) =>
                (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
              let moment := fun (w : Fin k → ℝ) =>
                |(z w j - mean (τ j)) - (z w i - mean (τ i))| ^ γ
              Integrable moment Q ∧
                (∫ w, moment w ∂Q) ≤
                  C * |τ j - τ i| ^ (γ / 2) * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ)) := by
  -- Fix the comparison event before choosing the moment order.
  filter_upwards [p2p_pair_lintegral_le Ω P W hW Z hZ] with ω hω
  intro T B γ hT hB hγ
  obtain ⟨A, hA, hcomp⟩ := hω T B hT hB
  obtain ⟨C, hC, hbridge⟩ := brownianBridgeFiniteDim_increment_root_moment_le γ hγ
  refine ⟨A * (2 * C), by positivity, ?_⟩
  intro k τ hτ hs ht y x β hβ
  obtain ⟨hden, hstep, hpair⟩ := hcomp τ hτ hs ht y x β hβ
  refine ⟨hden, hstep, ?_⟩
  dsimp only
  intro i j hij
  let s := τ 0
  let t := τ (Fin.last (k + 1))
  let mean := fun u : ℝ => (t - u) / (t - s) * y + (u - s) / (t - s) * x
  let z := fun (w : Fin k → ℝ) => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
  let z0 := fun (w : Fin k → ℝ) => (Fin.cons 0 (Fin.snoc w 0) : Fin (k + 2) → ℝ)
  let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  let BB0 := p2pFiniteDimLaw 1 0 0 0 τ hτ (by simp) (by intro w i; simp)
  let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
  let F := fun (p : ℝ × ℝ) => (p.2 - mean (τ j)) - (p.1 - mean (τ i))
  let X := fun w => F (z w i, z w j)
  let d := τ j - τ i
  let L := t - s
  have hd : 0 < d := sub_pos.mpr (hτ hij)
  have hL : 0 < L := sub_pos.mpr (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))
  have hdL : d ≤ L := by
    dsimp [d, L, t, s]
    have hi := hτ.monotone (Fin.zero_le i)
    have hj := hτ.monotone (Fin.le_last j)
    linarith
  have hzm (a : Fin (k + 2)) : Measurable (fun w : Fin k → ℝ => z w a) := (measurable_pi_apply a).comp (measurable_pinnedCoordinates (k := k) y x)
  have hz0m (a : Fin (k + 2)) : Measurable (fun w : Fin k → ℝ => z0 w a) := (measurable_pi_apply a).comp (measurable_pinnedCoordinates (k := k) 0 0)
  have hXm : Measurable X := by
    dsimp [X, F]
    exact ((hzm j).sub_const _).sub ((hzm i).sub_const _)
  -- Subtract the endpoint interpolant before taking the pair difference.
  have hcenter : BB.map X = BB0.map (fun w => z0 w j - z0 w i) := by
    have hc := brownianBridgeFiniteDim_map_centered_pair_eq_zero_endpoint_pair_provider k τ hτ y x i j hij
    have hm := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map (fun p => p.2 - p.1)) hc
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at hm
    exact hm
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hγnonneg : 0 ≤ γ := hγ0.le
  have hterminal := brownianBridge_increment_terminal_scale_le d L γ hd hdL hγnonneg
  -- The zero-endpoint bridge estimate controls the squared centered test.
  have htest2 : Measurable (fun a : ℝ => ENNReal.ofReal (|a| ^ (2 * γ))) := by fun_prop
  have heq : (∫⁻ w, ENNReal.ofReal (|X w| ^ (2 * γ)) ∂BB) =
      ∫⁻ w, ENNReal.ofReal (|z0 w j - z0 w i| ^ (2 * γ)) ∂BB0 := by
    rw [← lintegral_map htest2 hXm, hcenter]
    exact lintegral_map htest2 ((hz0m j).sub (hz0m i))
  let H := fun w => ENNReal.ofReal (|X w| ^ γ)
  have hroot : (∫⁻ w, H w ^ (2 : ℕ) ∂BB) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 * C) * d ^ (γ / 2)) := by
    have hsq (w : Fin k → ℝ) : H w ^ (2 : ℕ) = ENNReal.ofReal (|X w| ^ (2 * γ)) := by
      dsimp [H]
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (abs_nonneg _)]
      congr 2
      ring
    simp_rw [hsq]
    rw [heq]
    have hb := hbridge k τ hτ 0 0 i j hij
    change (∫⁻ w, ENNReal.ofReal (|z0 w j - z0 w i| ^ (2 * γ)) ∂BB0) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * (d ^ (γ / 2) + (d / L) ^ γ * (L ^ (γ / 2) + |0-0| ^ γ))) at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_self, abs_zero, Real.zero_rpow hγ0.ne', add_zero]
    nlinarith only [hterminal, hC.le]
  -- Apply the pair comparison to the centered observable.
  have htest : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|F p| ^ γ)) := by
    dsimp [F]
    fun_prop
  have hbound : (∫⁻ w, H w ∂Q) ≤
      ENNReal.ofReal (A * (2 * C) * |d| ^ (γ / 2) *
        (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) := by
    have hp := hpair i j hij _ htest
    change (∫⁻ w, H w ∂Q) ≤ ENNReal.ofReal
      (A * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
      (∫⁻ w, H w ^ (2 : ℕ) ∂BB) ^ (1 / 2 : ℝ) at hp
    refine hp.trans ((mul_le_mul_right hroot _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos hd]
    congr 1
    ring
  -- Finiteness of the lower integral gives Bochner integrability and the real bound.
  have hnonneg : ∀ w, 0 ≤ |X w| ^ γ := fun w => Real.rpow_nonneg (abs_nonneg _) _
  have hint : Integrable (fun w => |X w| ^ γ) Q :=
    (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop) (Eventually.of_forall hnonneg)).mp
      (ne_of_lt (hbound.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hint.1]
  exact (ENNReal.toReal_le_toReal (ne_of_lt (hbound.trans_lt ENNReal.ofReal_lt_top))
    ENNReal.ofReal_ne_top).mpr hbound |>.trans_eq (ENNReal.toReal_ofReal (by positivity))

end GreensCDRP

end
