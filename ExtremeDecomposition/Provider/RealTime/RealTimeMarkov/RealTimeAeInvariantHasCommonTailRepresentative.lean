module

public import ExtremeDecomposition.Proofs.RealInvariantEventRationalRepresentative
public import ExtremeDecomposition.Proofs.RationalInvariantTailPullback

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1, with the DY-A2 repair: an event invariant almost surely
under the real flow has an almost surely equal representative in the common
real invariant past tail. -/
theorem realTime_aeInvariant_has_commonTail_representative_provider
    {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P A) :
    ∃ B : Set (ProcessPath (fun _ : ℝ => E)),
      MeasurableSet[realTimeInvariantTailField p] B ∧
        ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ ω ∈ B := by
  -- Choose a literal rational invariant-tail representative under the given law.
  obtain ⟨B, hB, hAB⟩ :=
    realTime_aeInvariant_has_rationalInvariantTail_representative p ⟨P, hP⟩ A hA
  -- Its pullback belongs to the common field for the entire stationary class.
  have hpull : MeasurableSet[realTimeInvariantTailField p] (rationalSkeleton ⁻¹' B) :=
    (rationalInvariantTail_pullback_and_restrict p hp B hB).1
  -- Pullback membership is exactly the agreement supplied by the representative.
  exact ⟨rationalSkeleton ⁻¹' B, hpull, hAB⟩

end ExtremeDecomposition

end
