module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set
open scoped NNReal Topology

namespace KPZInvariance

def pairOnReal {T : ℝ≥0} (w : Fin 2 → C(Iic T, ℝ)) :
    C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  (⟨fun v => w 0 ⟨⟨v.1, v.2.1⟩, v.2.2⟩, by fun_prop⟩,
    ⟨fun v => w 1 ⟨⟨v.1, v.2.1⟩, v.2.2⟩, by fun_prop⟩)

end KPZInvariance

end
