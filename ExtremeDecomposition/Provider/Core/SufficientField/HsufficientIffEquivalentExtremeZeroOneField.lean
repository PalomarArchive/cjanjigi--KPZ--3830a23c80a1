module

public import ExtremeDecomposition.Provider.Core.SufficientField.ExistsUniqueExtremeZeroOneField
public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel
public import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn
public import ExtremeDecomposition.Provider.Core.Sufficiency.IsHSufficientOfEquivalentField

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

private theorem hsufficient_equivalent_extremeZeroOneField {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (hsep : @IsSeparableClass Ω m M) (m₀ m₁ : MeasurableSpace Ω)
    (hsuff : @IsHSufficient Ω m M m₀) (h₁ : @IsExtremeZeroOneField Ω m M m₁) :
    @AreMEquivalentFields Ω m M m₀ m₁ := by
  classical
  let : MeasurableSpace Ω := m
  obtain ⟨Q, hcond, hrows⟩ := hsuff
  have hsuff : IsHSufficient M m₀ := ⟨Q, hcond, hrows⟩
  have h₁le : m₁ ≤ m := fun A hA => ((h₁ A).mp hA).1
  refine ⟨hcond.1, h₁le, ?_⟩
  intro P hP
  constructor
  · -- Theorem 3.1 makes every sufficient-field event trivial under each extreme law.
    intro A hA
    have hA₁ : MeasurableSet[m₁] A := by
      refine (h₁ A).mpr ⟨hcond.1 A hA, ?_⟩
      intro R hR
      exact ((isExtremePoint_iff_isTrivialOn_provider M m₀ hsep hsuff R hR.1).mp hR).2 A hA
    exact ⟨A, hA₁, hcond.1 A hA, hcond.1 A hA, Filter.EventuallyEq.rfl⟩
  · intro A hA
    have hAext := (h₁ A).mp hA
    obtain ⟨hInt, hCE⟩ := hcond.2 P hP A hAext.1
    -- Theorem 3.1, steps 3° and 6°–7°, puts almost every row in the extreme class.
    have hext : ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ extremePoints M := by
      filter_upwards [ae_rows_trivial M m₀ Q hsep hcond hrows P hP] with ω hω
      exact (isExtremePoint_iff_isTrivialOn_provider M m₀ hsep hsuff
        (kernelRow Q ω) hω.1).mpr hω.2
    -- Use the field-measurable version in Dynkin's proof, as corrected in DY-E25.
    let f : Ω → ℝ := (P : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀]
    have hf : Measurable[m₀] f := stronglyMeasurable_condExp.measurable
    have hzeroone : ∀ᵐ ω ∂(P : Measure Ω), f ω = 0 ∨ f ω = 1 := by
      filter_upwards [hext, hCE] with ω hω hωCE
      change f ω = (Q.val ω A).toReal at hωCE
      rcases hAext.2 (kernelRow Q ω) hω with hz | ho
      · change Q.val ω A = 0 at hz
        exact Or.inl (hωCE.trans (by rw [hz]; rfl))
      · change Q.val ω A = 1 at ho
        exact Or.inr (hωCE.trans (by rw [ho]; rfl))
    let B : Set Ω := {ω | f ω = 1}
    let C : Set Ω := {ω | f ω = 0}
    have hB : MeasurableSet[m₀] B := hf (measurableSet_singleton 1)
    have hC : MeasurableSet[m₀] C := hf (measurableSet_singleton 0)
    -- The conditional integral identity on B says that A has full mass within B.
    have hBon : ∀ᵐ ω ∂(P : Measure Ω).restrict B,
        A.indicator (fun _ : Ω => (1 : ℝ)) ω = 1 := by
      apply (integral_eq_iff_of_ae_le (hInt.integrableOn) (integrable_const 1) ?_).mp
      · calc
          _ = ∫ ω in B, f ω ∂(P : Measure Ω) :=
            (setIntegral_condExp hcond.1 hInt hB).symm
          _ = _ := setIntegral_congr_fun (hcond.1 B hB) (fun _ hω => hω)
      · exact Filter.Eventually.of_forall (fun ω => by
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]
          · rw [Set.indicator_of_notMem hω]
            exact zero_le_one)
    -- The same identity on C says that A has zero mass within C.
    have hCoff : ∀ᵐ ω ∂(P : Measure Ω).restrict C,
        A.indicator (fun _ : Ω => (1 : ℝ)) ω = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun ω => ?_) hInt.integrableOn).mp
      · calc
          _ = ∫ ω in C, f ω ∂(P : Measure Ω) :=
            (setIntegral_condExp hcond.1 hInt hC).symm
          _ = ∫ _ in C, (0 : ℝ) ∂(P : Measure Ω) :=
            setIntegral_congr_fun (hcond.1 C hC) (fun _ hω => hω)
          _ = 0 := integral_zero _ _
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    -- B and C cover almost surely, so the indicators of A and B agree.
    refine ⟨B, hB, hcond.1 B hB, hAext.1, ?_⟩
    filter_upwards [hzeroone, ae_imp_of_ae_restrict hBon,
      ae_imp_of_ae_restrict hCoff] with ω hω hωB hωC
    rcases hω with hz | ho
    · have hnB : ω ∉ B := by change ¬ f ω = 1; rw [hz]; exact zero_ne_one
      rw [Set.indicator_of_notMem hnB]
      exact (hωC hz).symm
    · rw [Set.indicator_of_mem (show ω ∈ B from ho)]
      exact (hωB ho).symm

/-- Dynkin Theorem 3.2: the field of events trivial under every extreme law
characterizes H-sufficient fields up to equivalence under each law in the class. -/
theorem hsufficient_iff_equivalent_extremeZeroOneField_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (M : Set (@ProbabilityMeasure Ω m))
    (hsep : @IsSeparableClass Ω m M)
    (hex : ∃ m₀ : MeasurableSpace Ω, @IsHSufficient Ω m M m₀) :
    ∃ m₁ : MeasurableSpace Ω, @IsExtremeZeroOneField Ω m M m₁ ∧
      ∀ m₀ : MeasurableSpace Ω, m₀ ≤ m →
        (@IsHSufficient Ω m M m₀ ↔ @AreMEquivalentFields Ω m M m₀ m₁) := by
  let : MeasurableSpace Ω := m
  -- Equation (3.14) defines the zero-one field.
  obtain ⟨m₁, h₁, _⟩ := existsUnique_extremeZeroOneField_provider M
  obtain ⟨m₂, h₂⟩ := hex
  have heq₂ := hsufficient_equivalent_extremeZeroOneField (m := m) M hsep m₂ m₁ h₂ h₁
  have hsuff₁ := IsHSufficient.of_equivalentField_provider (m := m) M m₂ m₁ h₂ heq₂
  refine ⟨m₁, h₁, fun m₀ _ => ⟨?_, ?_⟩⟩
  · -- Dynkin's level-set argument identifies every H-sufficient field with (3.14).
    intro hsuff
    exact hsufficient_equivalent_extremeZeroOneField (m := m) M hsep m₀ m₁ hsuff h₁
  · -- Sufficiency transfers along equivalence of fields, retaining the same kernel.
    intro heq
    have hreverse : @AreMEquivalentFields Ω m M m₁ m₀ := by
      refine ⟨heq.2.1, heq.1, ?_⟩
      intro P hP
      obtain ⟨hforward, hbackward⟩ := heq.2.2 P hP
      constructor
      · intro A hA
        obtain ⟨B, hB, hBA⟩ := hbackward A hA
        exact ⟨B, hB, hBA.2.1, hBA.1, hBA.2.2.symm⟩
      · intro B hB
        obtain ⟨A, hA, hBA⟩ := hforward B hB
        exact ⟨A, hA, hBA.2.1, hBA.1, hBA.2.2.symm⟩
    exact IsHSufficient.of_equivalentField_provider (m := m) M m₁ m₀ hsuff₁ hreverse

end ExtremeDecomposition

end
