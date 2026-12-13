module

public import KPZErgodicity.General.Radon.FullSupportMetric
public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure
public import KPZErgodicity.Frozen.AppendixD.TestIntegral
public import KPZErgodicity.Frozen.AppendixD.QuotientTestFamily

/-!
Certified positivity of compact-test integrals in `sec:quotient`.
-/

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- In `sec:quotient`, every nonzero nonnegative compact test has a finite,
strictly positive integral against a full-support measure. -/
theorem test_integral_pos_provider (φ : QuotientTestFamily) (μ : FullSupportMeasure) (j : ℕ) :
    Integrable (φ.1 j) μ.1.1 ∧ 0 < (testIntegral μ.1 (φ.1 j)).1 := by
  exact ⟨(testIntegral μ.1 (φ.1 j)).2.1,
    (KPZErgodicity.Measure.full_support_test_iff φ μ.1).mp μ.2 j⟩

end KPZErgodicity.AppendixD

end
