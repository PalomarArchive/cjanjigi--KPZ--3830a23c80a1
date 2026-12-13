module

public import KPZErgodicity.Frozen.AppendixD.IsQuotientTestFamily
public import KPZErgodicity.General.Radon.TestRefinement
public import GreensCDRP.MeasureTheory.GaussianWeight

/-!
The test-family construction for `sec:quotient`, using fixed-window witnesses for LF density.
-/

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The fixed-window tests give a nonnegative LF-dense family with nonzero tests
and interval-supported witnesses, as required in `sec:quotient`. -/
theorem exists_quotient_test_family_provider : ∃ φ : ℕ → C_c(ℝ, ℝ),
    is_quotient_test_family φ := by
  obtain ⟨φ, hφ, hn, hi⟩ := KPZErgodicity.Measure.exists_strong_test_family
  exact ⟨φ, (fun j => (hφ.1 j).2.1),
    KPZErgodicity.Measure.lf_dense_of_fixed_window φ hφ, hn, hi⟩

end KPZErgodicity.AppendixD

end
