module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def replicaStarts (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 0, x 1]

end KPZInvariance

end
