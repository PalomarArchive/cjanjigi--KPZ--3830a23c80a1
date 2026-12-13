module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
A common predicate for complete separable metrics with prescribed topology and distance.
-/

@[expose] public section

namespace PathLaws

/-- A complete separable metric realizing a prescribed topology and distance,
as used in Appendix D, `sec:quotient`. -/
def CompleteSeparableMetricFor (A : Type*) (τ : TopologicalSpace A)
    (d : A → A → ℝ) : Prop :=
  ∃ M : MetricSpace A,
    (∀ x y, @dist _ M.toDist x y = d x y) ∧
    M.toUniformSpace.toTopologicalSpace = τ ∧
    @CompleteSpace A M.toUniformSpace ∧
    @TopologicalSpace.SeparableSpace A M.toUniformSpace.toTopologicalSpace

end PathLaws
