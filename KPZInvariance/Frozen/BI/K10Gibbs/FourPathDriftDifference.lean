module

public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def fourPathDriftDifference {T : ℝ≥0}
    (U : C(Iic T, EuclideanSpace ℝ (Fin 4))) (j : Fin 2) : C(Iic T, ℝ) :=
  ⟨fun v => U v (fourPathPair j 1) - U v (fourPathPair j 0),
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (fourPathPair j 1)).comp U.continuous).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (fourPathPair j 0)).comp U.continuous)⟩

end KPZInvariance

end
