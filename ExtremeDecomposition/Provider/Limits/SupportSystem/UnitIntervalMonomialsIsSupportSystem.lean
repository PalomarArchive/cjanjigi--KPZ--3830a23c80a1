module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem
public import ExtremeDecomposition.Proofs.IntervalMomentLimits
public import ExtremeDecomposition.Proofs.IntervalMomentClosure

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.2: the monomials form a countable support system of bounded
measurable functions on the unit interval. -/
theorem unitIntervalMonomials_isSupportSystem_provider :
    IsSupportSystem unitIntervalMonomials := by
  -- The monomials are indexed by the natural numbers.
  have hcount : unitIntervalMonomials.Countable := Set.countable_range _
  -- Each monomial is continuous and has absolute value at most one.
  have hbounded : ∀ f ∈ unitIntervalMonomials,
      IsBoundedMeasurable (inferInstance : MeasurableSpace unitInterval) f := by
    rintro f ⟨n, rfl⟩
    refine ⟨(continuous_subtype_val.pow n).measurable, 1, ?_⟩
    intro x
    rw [abs_of_nonneg (pow_nonneg x.property.1 n)]
    exact pow_le_one₀ x.property.1 x.property.2
  -- Combine the two defining properties established in §4.2.A–B.
  exact ⟨hcount, hbounded, unitIntervalMonomials_hasSupportLimitProperty,
    unitIntervalMonomials_hasSupportClosureProperty⟩

end ExtremeDecomposition

end
