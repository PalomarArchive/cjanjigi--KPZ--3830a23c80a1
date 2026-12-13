module

public import KPZInvariance.Frozen.BI.K12BBridgeInverse.BridgeBasisSubspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

open MeasureTheory

namespace KPZInvariance

noncomputable instance bridgeBasisSubspaceFiniteDimensional {ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (m : ℕ) :
    FiniteDimensional ℝ (bridgeBasisSubspace b m) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end KPZInvariance

end
