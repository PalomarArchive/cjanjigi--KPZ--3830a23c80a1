module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.AreMEquivalentFields
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExtremeDecomposition

private theorem ae_sets_of_equivalent {Ω : Type*} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {A B : Set Ω} (h : ArePEquivalent P A B) :
    A =ᵐ[(P : @Measure Ω m)] B := by
  filter_upwards [h.2.2] with x hx
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp_all

private theorem measurable_version {Ω : Type*} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (m₀ m₁ : MeasurableSpace Ω)
    (heq : ∀ A : Set Ω, MeasurableSet[m₀] A →
      ∃ B : Set Ω, MeasurableSet[m₁] B ∧ @ArePEquivalent Ω m P A B)
    (f : Ω → ℝ) (hf : StronglyMeasurable[m₀] f) :
    AEStronglyMeasurable[m₁] f (P : @Measure Ω m) := by
  classical
  let : MeasurableSpace Ω := m
  induction f, hf using StronglyMeasurable.induction with
  | @ind c A hA =>
    obtain ⟨B, hB, hAB⟩ := heq A hA
    refine ⟨B.indicator (fun _ => c), stronglyMeasurable_const.indicator hB, ?_⟩
    filter_upwards [ae_sets_of_equivalent P hAB] with x hx
    simp only [Set.indicator_apply, hx]
  | add hf hg _ _ ihf ihg => exact ihf.add ihg
  | @lim f g hf hg ih hlim =>
    let v : ℕ → Ω → ℝ := fun n => (ih n).mk (f n)
    have hv : ∀ n, StronglyMeasurable[m₁] (v n) :=
      fun n => (ih n).stronglyMeasurable_mk
    refine ⟨fun x => limsup (fun n => v n x) atTop,
      (Measurable.limsup (fun n => (hv n).measurable)).stronglyMeasurable, ?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (ih n).ae_eq_mk)] with x hx
    have hconv : Tendsto (fun n => v n x) atTop (𝓝 (g x)) := by
      have he : (fun n => v n x) = (fun n => f n x) := funext (fun n => (hx n).symm)
      rw [he]
      exact hlim x
    exact hconv.limsup_eq.symm

/-- Dynkin §3.1: equivalent fields retain the same common conditional kernel. -/
theorem commonConditionalKernel_of_equivalentField {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ m₁ : MeasurableSpace Ω)
    (Q : @MarkovKernel Ω m) (hQ : @IsCommonConditionalKernel Ω m M m₀ Q)
    (heq : @AreMEquivalentFields Ω m M m₀ m₁) : @IsCommonConditionalKernel Ω m M m₁ Q := by
  let : MeasurableSpace Ω := m
  refine ⟨heq.2.1, ?_⟩
  intro P hP A hA
  obtain ⟨hInt, hCE⟩ := hQ.2 P hP A hA
  refine ⟨hInt, ?_⟩
  -- Transport the measurable version separately under each probability.
  have hversion := measurable_version P m₀ m₁ (heq.2.2 P hP).1
    ((P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀])
    stronglyMeasurable_condExp
  -- Matched events give the defining integrals on the second field.
  have htransfer : (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀]
      =ᵐ[(P : @Measure Ω m)]
        (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₁] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq heq.2.1 hInt
      (fun _ _ _ => integrable_condExp.integrableOn) ?_ hversion
    intro B hB _
    obtain ⟨C, hC, hCB⟩ := (heq.2.2 P hP).2 B hB
    have hsets := ae_sets_of_equivalent P hCB
    calc
      _ = ∫ x in C, (P : @Measure Ω m)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] x ∂(P : @Measure Ω m) :=
        setIntegral_congr_set hsets.symm
      _ = ∫ x in C, A.indicator (fun _ : Ω => (1 : ℝ)) x ∂(P : @Measure Ω m) :=
        setIntegral_condExp hQ.1 hInt hC
      _ = _ := setIntegral_congr_set hsets
  exact htransfer.symm.trans hCE

/-- Dynkin §3.1: sufficiency is preserved by equivalence of fields under every law. -/
theorem IsSufficient.of_equivalentField_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ m₁ : MeasurableSpace Ω)
    (h : @IsSufficient Ω m M m₀) (heq : @AreMEquivalentFields Ω m M m₀ m₁) :
    @IsSufficient Ω m M m₁ := by
  let : MeasurableSpace Ω := m
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, commonConditionalKernel_of_equivalentField M m₀ m₁ Q hQ heq⟩

end ExtremeDecomposition

end
