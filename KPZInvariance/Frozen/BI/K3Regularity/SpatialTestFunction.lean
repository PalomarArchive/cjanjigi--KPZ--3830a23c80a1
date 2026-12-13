module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open scoped Topology

namespace KPZInvariance

abbrev SpatialTestFunction :=
  {f : ℝ → ℝ // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f}

end KPZInvariance

end
