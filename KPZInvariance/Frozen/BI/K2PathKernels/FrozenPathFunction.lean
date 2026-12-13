module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def frozenPathFunction (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ × ℝ → ℝ :=
  (Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator
    (fun q => f (X.IccExtend T.2 (s + T - q.1) - q.2))

end KPZInvariance
