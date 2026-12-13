module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovInvariantTailIsHSufficient
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.ExistsStationaryMarkovIsomorphism
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport
public import ExtremeDecomposition.Proofs.InvariantBarycentres

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: stationary distributions form a simplex, by Theorem 3.1
on stationary path laws and the constant-entrance-law isomorphism. -/
theorem stationaryDistributions_isSimplex_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsSimplex (stationaryDistributions p) := by
  -- The specification of §9.1 describes the Markov part of the path class.
  obtain ⟨spec, _, hlaws⟩ := exists_markovSpecification_provider
    (discreteTransitions p) (discreteTransitions_isMarkovTransitionFunction_provider p)
  -- Include the unit shift with all specification kernels in one family.
  let V : Sum (OrderDual ℤ) Unit → MarkovKernel (ℤ → E) :=
    Sum.elim spec.kernel (fun _ => shiftKernel (integerShift 1)
      (integerShift_measurable_provider 1))
  have hclass : stationaryMarkovLaws p = familyInvariantMeasures V := by
    rw [stationaryMarkovLaws_eq_shift_invariants_provider p, hlaws]
    ext P
    change (IsGibbsState spec P ∧ IsInvariantMeasure
      (shiftKernel (integerShift 1) _) P) ↔ ∀ i, IsInvariantMeasure (V i) P
    rw [isGibbsState_iff_forall_isInvariantMeasure_provider spec P]
    constructor
    · rintro ⟨hmarkov, hshift⟩ i
      cases i with
      | inl s => exact hmarkov s
      | inr u => exact hshift
    · intro h
      exact ⟨fun s => h (Sum.inl s), h (Sum.inr ())⟩
  have hconvex : IsConvexClass (stationaryMarkovLaws p) := by
    rw [hclass]
    exact familyInvariantMeasures_isConvexClass V
  -- The countable path B-space supplies a separating family for this subclass.
  have hBSpace : IsBSpace (ℤ → E) := processPath_isBSpace_provider (fun _ : ℤ => E)
  have hsep : IsSeparableClass (stationaryMarkovLaws p) := by
    obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hBSpace.isSeparableClass_provider
    exact ⟨𝒜, hcount, hmeas, fun P _ R _ h =>
      hseparate P (mem_univ P) R (mem_univ R) h⟩
  -- Theorem 12.1 and Theorem 3.1 give the simplex of stationary path laws.
  have hpath : IsSimplex (stationaryMarkovLaws p) :=
    (decomposition_of_hsufficient_provider _ _ hsep
      (stationaryMarkov_invariantTail_isHSufficient_provider p)).2.2 hconvex
  -- Transport along the constant-entrance-law isomorphism of §12.2.
  obtain ⟨T, hT, _⟩ := exists_stationaryMarkov_isomorphism_provider p
  exact (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider
    _ _ T hT).2.mpr hpath

end ExtremeDecomposition

end
