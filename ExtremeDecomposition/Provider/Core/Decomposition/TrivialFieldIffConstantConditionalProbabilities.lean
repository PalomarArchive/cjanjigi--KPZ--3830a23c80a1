module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn

@[expose] public section

open MeasureTheory Set Filter

namespace ExtremeDecomposition

private theorem zero_one_of_indicator_constant {Ω : Type*} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (c : ℝ) (hc : A.indicator (fun _ : Ω => (1 : ℝ)) =ᵐ[(P : @Measure Ω m)] fun _ => c) :
    (P : @Measure Ω m) A = 0 ∨ (P : @Measure Ω m) A = 1 := by
  classical
  obtain ⟨ω, hω⟩ := hc.exists
  by_cases hmem : ω ∈ A
  · have hc1 : c = 1 := by simpa only [indicator_of_mem hmem] using hω.symm
    right
    apply (mem_ae_iff_prob_eq_one hA).mp
    filter_upwards [hc] with x hx
    by_contra hnot
    simp only [indicator_of_notMem hnot, hc1] at hx
    exact zero_ne_one hx
  · have hc0 : c = 0 := by simpa only [indicator_of_notMem hmem] using hω.symm
    left
    have hnot : ∀ᵐ x ∂(P : @Measure Ω m), x ∉ A := by
      filter_upwards [hc] with x hx
      intro hxA
      simp only [indicator_of_mem hxA, hc0] at hx
      exact one_ne_zero hx
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hnot)

/-- Dynkin Theorem 3.1, step 1°: triviality of a field is equivalent to constancy
of its measurable functions and to constant conditional probabilities. -/
theorem trivialField_iff_constant_conditionalProbabilities_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (P : @ProbabilityMeasure Ω m) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) :
    (@IsTrivialOn Ω m P m₀ ↔
      ∀ Z : Ω → ℝ, @Measurable Ω ℝ m₀ inferInstance Z →
        ∃ c : ℝ, Z =ᵐ[(P : @Measure Ω m)] fun _ => c) ∧
    (@IsTrivialOn Ω m P m₀ ↔
      ∀ A : Set Ω, MeasurableSet[m] A →
        Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) ∧
          (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] =ᵐ[(P : @Measure Ω m)]
            fun _ => (P : @Measure Ω m).real A) := by
  classical
  -- Rational level sets all have probability zero or one.
  have hconstant : @IsTrivialOn Ω m P m₀ →
      ∀ Z : Ω → ℝ, @Measurable Ω ℝ m₀ inferInstance Z → ∃ c : ℝ, Z =ᵐ[(P : @Measure Ω m)] fun _ => c := by
    intro htriv Z hZ
    have hlevels : ∀ q : ℚ, ∀ᵐ x ∂(P : @Measure Ω m),
        (Z x ≤ (q : ℝ)) ↔ (P : @Measure Ω m) {y | Z y ≤ (q : ℝ)} = 1 := by
      intro q
      have hq : MeasurableSet[m₀] {y | Z y ≤ (q : ℝ)} :=
        measurableSet_le hZ measurable_const
      rcases htriv.2 _ hq with hzero | hone
      · have hnot : ∀ᵐ x ∂(P : @Measure Ω m), ¬ Z x ≤ (q : ℝ) := ae_iff.mpr (by simpa only [not_not] using hzero)
        filter_upwards [hnot] with x hx
        simp only [hx, hzero, zero_ne_one]
      · have hyes : ∀ᵐ x ∂(P : @Measure Ω m), Z x ≤ (q : ℝ) :=
          (mem_ae_iff_prob_eq_one (hm₀ _ hq)).mpr hone
        filter_upwards [hyes] with x hx
        simp only [hx, hone]
    have hall := (ae_all_iff).mpr hlevels
    obtain ⟨ω, hω⟩ := hall.exists
    refine ⟨Z ω, hall.mono fun x hx => le_antisymm ?_ ?_⟩
    · by_contra h
      obtain ⟨q, hωq, hqx⟩ := exists_rat_btwn (lt_of_not_ge h)
      exact (not_le_of_gt hqx) ((hx q).mpr ((hω q).mp hωq.le))
    · by_contra h
      obtain ⟨q, hxq, hqω⟩ := exists_rat_btwn (lt_of_not_ge h)
      exact (not_le_of_gt hqω) ((hω q).mpr ((hx q).mp hxq.le))
  constructor
  · constructor
    · exact hconstant
    · intro h
      refine ⟨hm₀, fun A hA => ?_⟩
      obtain ⟨c, hc⟩ := h (A.indicator (fun _ : Ω => (1 : ℝ)))
        (measurable_const.indicator hA)
      exact zero_one_of_indicator_constant (m := m) P A (hm₀ _ hA) c hc
  · constructor
    · intro htriv A hA
      have hint : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : @Measure Ω m) :=
        (integrable_const 1).indicator hA
      -- The conditional expectation is field measurable, hence constant.
      obtain ⟨c, hc⟩ := hconstant htriv
        ((P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀])
        stronglyMeasurable_condExp.measurable
      -- Integration identifies the constant as the probability of the event.
      have hid : c = (P : @Measure Ω m).real A := by
        calc
          c = ∫ x, c ∂(P : @Measure Ω m) := by simp only [integral_const, probReal_univ, one_smul]
          _ = ∫ x, ((P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀]) x
              ∂(P : @Measure Ω m) := (integral_congr_ae hc).symm
          _ = ∫ x, A.indicator (fun _ : Ω => (1 : ℝ)) x ∂(P : @Measure Ω m) :=
            integral_condExp hm₀
          _ = (P : @Measure Ω m).real A := integral_indicator_one hA
      exact ⟨hint, hid ▸ hc⟩
    · intro h
      refine ⟨hm₀, fun A hA => ?_⟩
      -- On field events the indicator is its own conditional expectation.
      have hself := condExp_of_stronglyMeasurable hm₀
        (stronglyMeasurable_const.indicator hA) (h A (hm₀ _ hA)).1
      have hc := (h A (hm₀ _ hA)).2
      rw [hself] at hc
      exact zero_one_of_indicator_constant (m := m) P A (hm₀ _ hA) _ hc

end ExtremeDecomposition

end
