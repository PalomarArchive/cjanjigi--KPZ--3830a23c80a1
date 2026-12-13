module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import GreensCDRP.Continuity.KCRoundNest
import PathLaws.KolmogorovChentsov.RpowBasic
import PathLaws.KolmogorovChentsov.Modification

/-!
# Provider for `thm:KC` (b)

The moment bound, dyadic agreement and path continuity imply equality at each point.
If the original process also has continuous paths almost surely, density gives simultaneous
agreement.
-/

@[expose] public section

namespace GreensCDRP.Provider

open PathLaws

open MeasureTheory

universe u v

/-- The version and indistinguishability conclusions of `thm:KC` (b). -/
theorem kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics :
    ∀ m : ℕ, ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S, (∀ s, Measurable (X s)) →
    ∀ (A : ℝ) (α : Fin (m + 2) → ℝ) (ν : ℝ), 0 ≤ A → (∀ i, 0 < α i) → 0 < ν →
      (∀ r s : ↥(kolmogorovChentsovIndexSet m δ),
        ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i))) →
    ∀ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
      (∀ ω, Continuous fun s => Y s ω) →
      (∀ s, Measurable (Y s)) →
      (∀ s : ↥(kolmogorovChentsovIndexSet m δ), s.1 ∈ kolmogorovChentsovDyadicSet m δ → ∀ᵐ ω ∂μ, Y s ω = X s ω) →
      (∀ s, ∀ᵐ ω ∂μ, Y s ω = X s ω) ∧
      ((∀ᵐ ω ∂μ, Continuous fun s => X s ω) → ∀ᵐ ω ∂μ, ∀ s, Y s ω = X s ω) :=
  by
  intro m δ hδ S _ _ _ _ _ Ω _ μ _ X hX A α ν hA hα hν hmom Y hYc hYm hYD
  refine ⟨fun s => ?_, fun hXc => ?_⟩
  · obtain ⟨u, huD, hclose, hu⟩ := exists_seq_kcDyadicSet_tendsto s
    -- The dyadic increment moments vanish by the moment hypothesis.
    have hmoment : Filter.Tendsto
        (fun n => ∫⁻ ω, edist (X (u n) ω) (X s ω) ^ ν ∂μ)
        Filter.atTop (nhds 0) := by
      have hτ : ∀ i, 1 ≤ ((m + 2 : ℕ) : ℝ) + α i := fun i => by
        have := hα i
        have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hbound : ∀ n : ℕ, ∫⁻ ω, edist (X (u n) ω) (X s ω) ^ ν ∂μ ≤
          ENNReal.ofReal (A * (((m + 2 : ℕ) : ℝ) * (1 / 2) ^ n)) := by
        intro n
        calc ∫⁻ ω, edist (X (u n) ω) (X s ω) ^ ν ∂μ
            = ∫⁻ ω, ENNReal.ofReal (dist (X (u n) ω) (X s ω) ^ ν) ∂μ := by
              simp only [ofReal_dist_rpow _ _ hν.le]
          _ ≤ ENNReal.ofReal (A * ∑ i, |(u n).1 i - s.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i)) :=
              hmom s (u n)
          _ ≤ ENNReal.ofReal (A * (((m + 2 : ℕ) : ℝ) * (1 / 2) ^ n)) := by
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hA)
              have hle : ∀ i, |(u n).1 i - s.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i) ≤ (1 / 2) ^ n := by
                intro i
                have h0 : 0 ≤ |(u n).1 i - s.1 i| := abs_nonneg _
                have h1 : |(u n).1 i - s.1 i| ≤ 1 := by
                  have := hclose n i
                  have : (1 : ℝ) / 2 ^ n ≤ 1 := by
                    rw [div_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
                  linarith
                calc |(u n).1 i - s.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i)
                    ≤ |(u n).1 i - s.1 i| ^ (1 : ℝ) := by
                      rcases h0.eq_or_lt with h | h
                      · rw [← h, Real.zero_rpow (by linarith [hτ i]), Real.zero_rpow one_ne_zero]
                      · exact Real.rpow_le_rpow_of_exponent_ge h h1 (hτ i)
                  _ = |(u n).1 i - s.1 i| := Real.rpow_one _
                  _ ≤ (1 / 2) ^ n := by rw [one_div_pow]; exact (hclose n i).le
              calc ∑ i, |(u n).1 i - s.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i)
                  ≤ ∑ _i : Fin (m + 2), ((1 : ℝ) / 2) ^ n := Finset.sum_le_sum fun i _ => hle i
                _ = ((m + 2 : ℕ) : ℝ) * (1 / 2) ^ n := by simp
      have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (A * (((m + 2 : ℕ) : ℝ) * (1 / 2) ^ n)))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => A * (((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n))
            Filter.atTop (nhds (A * (((m + 2 : ℕ) : ℝ) * 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
        simpa using ENNReal.tendsto_ofReal h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => zero_le) hbound
    have hzero : ∀ ε : ℝ, 0 < ε → μ {ω | ε ≤ dist (X s ω) (Y s ω)} = 0 := by
      intro ε hε
      have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
      let E₁ : ℕ → Set Ω := fun n => {ω | ε / 3 ≤ dist (X s ω) (X (u n) ω)}
      let E₂ : ℕ → Set Ω := fun n => {ω | ε / 3 ≤ dist (X (u n) ω) (Y (u n) ω)}
      let E₃ : ℕ → Set Ω := fun n => {ω | ε / 3 ≤ dist (Y (u n) ω) (Y s ω)}
      -- The triangle inequality gives the three ε/3 events of the source argument.
      have hthree (n : ℕ) : μ {ω | ε ≤ dist (X s ω) (Y s ω)} ≤
          μ (E₁ n) + μ (E₂ n) + μ (E₃ n) := by
        have hsub : {ω | ε ≤ dist (X s ω) (Y s ω)} ⊆ E₁ n ∪ E₂ n ∪ E₃ n := by
          intro ω hω
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, E₁, E₂, E₃] at h
          have htriangle := dist_triangle (X s ω) (X (u n) ω) (Y s ω)
          have htriangle' := dist_triangle (X (u n) ω) (Y (u n) ω) (Y s ω)
          change ε ≤ dist (X s ω) (Y s ω) at hω
          linarith only [h.1.1, h.1.2, h.2, htriangle, htriangle', hω]
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
      -- Markov's inequality sends the first probability to zero.
      let c : ENNReal := ENNReal.ofReal (ε / 3) ^ ν
      have hc0 : c ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε3)
        ENNReal.ofReal_ne_top).ne'
      have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero
        (ENNReal.ofReal_pos.mpr hε3).ne' ENNReal.ofReal_ne_top
      have hMarkov (n : ℕ) : μ (E₁ n) ≤
          (∫⁻ ω, edist (X (u n) ω) (X s ω) ^ ν ∂μ) / c := by
        apply (measure_mono (fun ω hω => ?_)).trans
          (meas_ge_le_lintegral_div (((hX (u n)).edist (hX s)).aemeasurable.pow_const ν)
            hc0 hctop)
        apply ENNReal.rpow_le_rpow _ hν.le
        rw [edist_dist, dist_comm]
        exact ENNReal.ofReal_le_ofReal hω
      have hfirst : Filter.Tendsto (fun n => μ (E₁ n)) Filter.atTop (nhds 0) := by
        have hdiv := ENNReal.Tendsto.div_const hmoment (Or.inr hc0)
        rw [ENNReal.zero_div] at hdiv
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
          (fun _ => zero_le) hMarkov
      -- The middle probability is zero by agreement at the dyadic points.
      have hmiddle (n : ℕ) : μ (E₂ n) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hYD (u n) (huD n)] with ω hω
        change ¬ ε / 3 ≤ dist (X (u n) ω) (Y (u n) ω)
        rw [hω, dist_self]
        exact not_le.mpr hε3
      -- Path continuity gives pointwise convergence, hence vanishing last probability.
      have hYlim : TendstoInMeasure μ (fun n => Y (u n)) Filter.atTop (Y s) :=
        tendstoInMeasure_of_tendsto_ae_of_measurable_edist
          (fun n => (hYm (u n)).edist (hYm s))
          (Filter.Eventually.of_forall fun ω => (hYc ω).continuousAt.tendsto.comp hu)
      have hlast : Filter.Tendsto (fun n => μ (E₃ n)) Filter.atTop (nhds 0) :=
        tendstoInMeasure_iff_dist.mp hYlim (ε / 3) hε3
      have hsum : Filter.Tendsto (fun n => μ (E₁ n) + μ (E₂ n) + μ (E₃ n))
          Filter.atTop (nhds 0) := by
        simp_rw [hmiddle, add_zero]
        simpa only [add_zero] using hfirst.add hlast
      exact le_antisymm (ge_of_tendsto' hsum hthree) zero_le
    -- Intersect countably many null exceptional events to conclude equality.
    have hsmall : ∀ᵐ ω ∂μ, ∀ n : ℕ, dist (X s ω) (Y s ω) < 1 / ((n : ℝ) + 1) := by
      apply ae_all_iff.mpr
      intro n
      have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      simpa only [Set.mem_ofPred_eq, not_le] using
        (measure_eq_zero_iff_ae_notMem.mp (hzero _ hn))
    filter_upwards [hsmall] with ω hω
    exact (dist_eq_zero.mp (le_antisymm
      (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hω n).le))
      dist_nonneg)).symm
  · -- Continuous paths that agree on the countable dense set agree everywhere.
    have := countable_kcDyadic_subtype m δ
    have h1 : ∀ᵐ ω ∂μ, ∀ s : {s : ↥(kolmogorovChentsovIndexSet m δ) // s.1 ∈ kolmogorovChentsovDyadicSet m δ},
        Y s ω = X s ω := ae_all_iff.mpr fun s => hYD s.1 s.2
    filter_upwards [h1, hXc] with ω h1ω hXω
    have heq : (fun s => Y s ω) = fun s => X s ω :=
      Continuous.ext_on (dense_kcDyadicSet m δ) (hYc ω) hXω (fun s hs => h1ω ⟨s, hs⟩)
    exact fun s => congrFun heq s


end GreensCDRP.Provider

end
