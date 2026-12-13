module

public import KPZErgodicity.Frozen.AppendixD.TestIntegral
public import KPZErgodicity.Frozen.AppendixD.QuotientTestFamily

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `d_{M₊(ℝ)}` in `sec:quotient`, with the paper's sum starting at index one. -/
noncomputable def dPositiveRadon (φ : QuotientTestFamily)
    (μ ν : PositiveRadonMeasure) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
    min (|(testIntegral μ (φ.1 j)).1 - (testIntegral ν (φ.1 j)).1|) 1

end KPZErgodicity.AppendixD

end
