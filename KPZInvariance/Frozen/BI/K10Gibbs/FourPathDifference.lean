module

public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def fourPathDifference {T : ℝ≥0} (x : EuclideanSpace ℝ (Fin 4))
    (w : Fin 4 → C(ℝ≥0, ℝ)) (j : Fin 2) : C(Iic T, ℝ) :=
  ⟨fun v => (x (fourPathPair j 1) + w (fourPathPair j 1) v.1) -
    (x (fourPathPair j 0) + w (fourPathPair j 0) v.1), by fun_prop⟩

end KPZInvariance

end
