module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftCesaroIsAsymptoticallyHSufficient
public import ExtremeDecomposition.Proofs.InvariantBarycentres

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1 applied to Lemma 6.1: the invariant probabilities of a
measurable shift on a B-space form a simplex. -/
theorem invariantMeasures_shiftKernel_isSimplex_provider {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsSimplex (invariantMeasures (shiftKernel T hT)) := by
  -- Restrict the separating family of §4.2 to the invariant probabilities.
  have hsep : IsSeparableClass (invariantMeasures (shiftKernel T hT)) := by
    obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hΩ.isSeparableClass_provider
    exact ⟨𝒜, hcount, hmeas, fun P _ R _ h =>
      hseparate P (mem_univ P) R (mem_univ R) h⟩
  -- Lemma 6.1 gives H-sufficiency of the invariant field.
  have hsuff : IsHSufficient (invariantMeasures (shiftKernel T hT))
      (MeasurableSpace.invariants T) :=
    (shift_cesaro_isAsymptoticallyHSufficient_provider hΩ T hT).2
  -- Barycentre closure follows from (3.17) for the singleton kernel family.
  have hconvex : IsConvexClass (invariantMeasures (shiftKernel T hT)) := by
    have hfamily : familyInvariantMeasures (fun _ : Unit => shiftKernel T hT) =
        invariantMeasures (shiftKernel T hT) := by
      ext P
      exact ⟨fun h => h (), fun h _ => h⟩
    rw [← hfamily]
    exact familyInvariantMeasures_isConvexClass _
  -- The convex-class conclusion of Theorem 3.1 is the required simplex.
  exact (decomposition_of_hsufficient_provider _ _ hsep hsuff).2.2 hconvex

end ExtremeDecomposition

end
