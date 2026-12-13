module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.PreservesConditionalExpectations
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPullout
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Lemma 3.1, (3.19): an invariant law gives the same conditional
expectations before and after applying the kernel, on an invariant field. -/
theorem invariantField_preservesConditionalExpectations_provider {Ω : Type*}
    [m : MeasurableSpace Ω] (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) (hinv : ∀ A : Set Ω, MeasurableSet[m₀] A → @IsQInvariant Ω m Q A)
    (P : @ProbabilityMeasure Ω m) (hP : @IsInvariantMeasure Ω m Q P) :
    @PreservesConditionalExpectations Ω m m₀ P Q := by
  classical
  let : IsMarkovKernel Q.val := Q.property
  -- Invariance identifies the integrated kernel rows with the original law.
  have hcomp : Q.val ∘ₘ (P : @Measure Ω m) = (P : @Measure Ω m) := by
    apply @Measure.ext Ω m
    intro A hA
    rw [Measure.bind_apply hA Q.val.aemeasurable]
    exact (hP A hA).2.symm
  have hkernel (u : Ω → ℝ) (hu : Integrable u (P : @Measure Ω m)) :
      Integrable (fun ω => ∫ x, u x ∂Q.val ω) (P : @Measure Ω m) ∧
      (∫ ω, ∫ x, u x ∂Q.val ω ∂(P : @Measure Ω m)) = ∫ x, u x ∂(P : @Measure Ω m) := by
    have hucomp : Integrable u ((Q.val ∘ₖ Kernel.const Unit (P : @Measure Ω m)) ()) := by
      change Integrable u (Q.val ∘ₘ (P : @Measure Ω m))
      rw [hcomp]
      exact hu
    refine ⟨hucomp.integral_comp, ?_⟩
    exact (Kernel.integral_comp hucomp).symm.trans (congrArg (fun μ => ∫ x, u x ∂μ) hcomp)
  refine ⟨hm₀, fun f hf => ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  have hfint : Integrable f (P : @Measure Ω m) :=
    ⟨hf.1.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _
      (fun x => (Real.norm_eq_abs (f x)).trans_le (hC x)))⟩
  let Qf : Ω → ℝ := fun ω => ∫ x, f x ∂Q.val ω
  have hfrow (ω : Ω) : Integrable f (Q.val ω) :=
    ⟨hf.1.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _
      (fun x => (Real.norm_eq_abs (f x)).trans_le (hC x)))⟩
  have hQfint : Integrable Qf (P : @Measure Ω m) := (hkernel f hfint).1
  refine ⟨Qf, (fun ω => ⟨hfrow ω, rfl⟩), hfint, hQfint, ?_⟩
  -- Apply (3.18) with the indicator of each event in the invariant field.
  have hsets (A : Set Ω) (hA : MeasurableSet[m₀] A) :
      ∫ x in A, f x ∂(P : @Measure Ω m) = ∫ x in A, Qf x ∂(P : @Measure Ω m) := by
    have hg : IsBoundedMeasurable m₀ (A.indicator (fun _ => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hA, 1, fun x => ?_⟩
      by_cases hx : x ∈ A <;> simp [hx]
    obtain ⟨u, v, hu, hv, huv⟩ :=
      @invariantField_pullout_provider Ω m Q m₀ hm₀ hinv f _ hf hg
    have heq : (fun ω => ∫ x, A.indicator f x ∂Q.val ω) = A.indicator Qf := by
      funext ω
      have hvω := (hv ω).2
      have huω := (hu ω).2
      have h := hvω.symm.trans ((huv ω).trans (congrArg (fun z => A.indicator (fun _ => (1 : ℝ)) ω * z) huω))
      by_cases hω : ω ∈ A <;> simpa [← Set.indicator_mul_left, hω, Qf] using h
    have hi := (hkernel (A.indicator f) (hfint.indicator (hm₀ A hA))).2
    rw [heq, integral_indicator (hm₀ A hA), integral_indicator (hm₀ A hA)] at hi
    exact hi.symm
  -- The defining integrals determine conditional expectation uniquely.
  apply ae_eq_condExp_of_forall_setIntegral_eq hm₀ hQfint
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun A hA _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hm₀ hfint hA, hsets A hA]

end ExtremeDecomposition

end
