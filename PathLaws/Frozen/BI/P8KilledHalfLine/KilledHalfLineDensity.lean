module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace PathLaws

open ProbabilityTheory Set
open scoped NNReal

noncomputable section

def killedHalfLineDensity (v : Ioi (0 : ℝ)) (a : ℝ≥0) (b : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator
    (fun y => gaussianPDFReal 0 (2 * v.1.toNNReal) (y - a) -
      gaussianPDFReal 0 (2 * v.1.toNNReal) (y + a)) b

end

end PathLaws

end
