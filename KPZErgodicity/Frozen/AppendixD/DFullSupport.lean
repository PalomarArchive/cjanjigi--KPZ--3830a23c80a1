module

public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure
public import KPZErgodicity.Frozen.AppendixD.TestIntegral
public import KPZErgodicity.Frozen.AppendixD.QuotientTestFamily

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `d_{M_{>0}}` in `lem:subspace`. Full support and the nonzero nonnegative tests
ensure that every reciprocal in this formula has a strictly positive denominator. -/
noncomputable def dFullSupport (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
    min (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1| +
      |1 / (testIntegral μ.1 (φ.1 j)).1 - 1 / (testIntegral ν.1 (φ.1 j)).1|) 1

end KPZErgodicity.AppendixD

end
