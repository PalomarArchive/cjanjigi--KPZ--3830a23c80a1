module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def fourPathPosition {T : ℝ≥0}
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) (v : Iic T) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i => X i ⟨v.1, v.1.2, v.2⟩)

end KPZInvariance

end
