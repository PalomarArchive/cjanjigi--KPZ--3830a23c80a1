module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set
open scoped NNReal Topology

namespace KPZInvariance

def pathDifference {T : ℝ≥0}
    (X1 X2 : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : C(Iic T, ℝ) :=
  ⟨fun v => X2 ⟨v.1, v.1.2, v.2⟩ - X1 ⟨v.1, v.1.2, v.2⟩, by fun_prop⟩

end KPZInvariance

end
