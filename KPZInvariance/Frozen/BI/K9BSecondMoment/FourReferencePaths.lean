module

public import PathLaws.Frozen.BI.P10aBridgeDisintegration.BrownianSegment
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

def fourReferencePaths (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin 4))
    (w : Fin 4 → C(ℝ≥0, ℝ)) : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  fun i => PathLaws.brownianSegment T (x i) (w i)

end KPZInvariance

end
