module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationGibbsStates
public import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffForallIsInvariantMeasure
public import ExtremeDecomposition.Proofs.InvariantBarycentres

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin §5.1: Gibbs states are closed under barycentres, since they are
exactly the probabilities invariant under every specification kernel. -/
theorem Specification.gibbsStates_isConvexClass_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω) :
    IsConvexClass spec.gibbsStates := by
  -- The characterization following (5.1) identifies the two classes.
  have hclass : spec.gibbsStates = familyInvariantMeasures spec.kernel := by
    ext P
    exact isGibbsState_iff_forall_isInvariantMeasure_provider spec P
  -- Barycentric closure of family-invariant probabilities gives the claim.
  have hconvex := familyInvariantMeasures_isConvexClass spec.kernel
  rw [hclass]
  exact hconvex

end ExtremeDecomposition

end
