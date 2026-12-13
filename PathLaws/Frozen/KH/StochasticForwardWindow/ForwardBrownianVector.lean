module

public import PathLaws.Frozen.BI.P2TwoSided.ReanchorPath
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped NNReal

namespace PathLaws.StochasticIntegral

def forwardBrownianVector
    {Ω ι : Type*} (B : ι → Ω → C(ℝ, ℝ)) (x : ℝ)
    (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => reanchorPath x (B i ω) (u : ℝ))

end PathLaws.StochasticIntegral

end
