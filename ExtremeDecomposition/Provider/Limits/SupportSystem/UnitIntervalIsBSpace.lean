module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Provider.Limits.SupportSystem.UnitIntervalMonomialsIsSupportSystem

@[expose] public section

namespace ExtremeDecomposition

/-- Dynkin §4.2: the unit interval is a B-space, with the monomials as its
support system. -/
theorem unitInterval_isBSpace_provider : IsBSpace unitInterval := by
  -- Use the monomial support system exhibited in §4.2.
  have hsupport : IsSupportSystem unitIntervalMonomials :=
    unitIntervalMonomials_isSupportSystem_provider
  exact ⟨unitIntervalMonomials, hsupport⟩

end ExtremeDecomposition

end
