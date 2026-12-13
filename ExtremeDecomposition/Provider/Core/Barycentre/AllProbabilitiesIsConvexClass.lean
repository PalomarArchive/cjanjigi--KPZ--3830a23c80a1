module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Proofs.BarycentreBind

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(i): mixing probability measures gives a probability measure,
so the class of all probabilities is convex in the barycentric sense. -/
theorem all_probabilities_isConvexClass_provider {Ω : Type*} [MeasurableSpace Ω] :
    IsConvexClass (Set.univ : Set (ProbabilityMeasure Ω)) := by
  intro μ
  -- The rows are measurable for the natural evaluation field.
  have hrows : Measurable (fun R : (Set.univ : Set (ProbabilityMeasure Ω)) =>
      (R.val : Measure Ω)) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  -- Evaluation on the whole space shows that the mixture has mass one.
  have hprob : IsProbabilityMeasure
      ((μ : Measure (Set.univ : Set (ProbabilityMeasure Ω))).bind
        (fun R => (R.val : Measure Ω))) :=
    isProbabilityMeasure_bind hrows.aemeasurable
      (Filter.Eventually.of_forall fun R => R.val.prop)
  -- The mixture represents its own barycentre by the evaluation identity (2.1).
  refine ⟨⟨⟨_, hprob⟩, Set.mem_univ _⟩, ?_⟩
  exact (isBarycentre_iff_eq_bind_provider _ μ _).2 rfl

end ExtremeDecomposition

end
