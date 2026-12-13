module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- Ordinary density of the tests `φ_j` among nonnegative compact tests in
`sec:quotient`, using the standard locally convex inductive-limit (LF) topology.
A seminorm is LF-continuous precisely when its restriction to each subspace supported
in `[-k,k]` is bounded by a constant times the sup norm. The bounded-continuous-function
norm below is that sup norm. Finite sums of these seminorms cover finite intersections
of seminorm balls, so this expresses ordinary closure of the family's range.
Approximation by a sequence sharing one compact window is not required. -/
def is_dense_in_compactly_supported (φ : ℕ → C_c(ℝ, ℝ)) : Prop :=
  ∀ ψ : C_c(ℝ, ℝ), (∀ x : ℝ, 0 ≤ ψ x) →
    ∀ ε : ℝ, 0 < ε → ∀ p : Seminorm ℝ C_c(ℝ, ℝ),
      (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
        ∀ g : C_c(ℝ, ℝ), tsupport g ⊆ Set.Icc (-(k : ℝ)) (k : ℝ) →
          p g ≤ C * ‖g.toBoundedContinuousFunction‖) →
      ∃ j : ℕ, p (φ j - ψ) < ε

end KPZErgodicity.AppendixD

end
