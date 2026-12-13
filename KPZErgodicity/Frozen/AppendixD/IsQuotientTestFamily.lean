module

public import KPZErgodicity.Frozen.AppendixD.IsDenseInCompactlySupported

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The nonnegative tests `φ_j` of `sec:quotient`, with ordinary LF density
and the printed nonzero-test and interval-support requirements. -/
def is_quotient_test_family (φ : ℕ → C_c(ℝ, ℝ)) : Prop :=
  (∀ j : ℕ, ∀ x : ℝ, 0 ≤ φ j x) ∧ is_dense_in_compactly_supported φ ∧
    (∀ j : ℕ, φ j ≠ 0) ∧
    ∀ a b : ℝ, a < b → ∃ j : ℕ, tsupport (φ j) ⊆ Set.Ioo a b

end KPZErgodicity.AppendixD

end
