module

public import KPZErgodicity.Frozen.AppendixD.IsQuotientTestFamily

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- An admissible choice of `φ_j` for both distances in `sec:quotient`. -/
abbrev QuotientTestFamily := {φ : ℕ → C_c(ℝ, ℝ) // is_quotient_test_family φ}

end KPZErgodicity.AppendixD

end
