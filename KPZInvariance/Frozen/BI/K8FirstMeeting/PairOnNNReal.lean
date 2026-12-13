module

public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set
open scoped NNReal Topology

namespace KPZInvariance

def pairOnNNReal {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Fin 2 → C(Iic T, ℝ) :=
  ![⟨fun v => p.1 ⟨v.1, v.1.2, v.2⟩, by fun_prop⟩,
    ⟨fun v => p.2 ⟨v.1, v.1.2, v.2⟩, by fun_prop⟩]

end KPZInvariance

end
