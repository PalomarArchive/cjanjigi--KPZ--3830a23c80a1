-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledHalfLine

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

theorem integral_killedHalfLineDensity (a b : ℝ≥0) :
    IntegrableOn
        (fun v : ℝ =>
          if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0)
        (Set.Ioi 0) volume ∧
      (∫ v in Set.Ioi (0 : ℝ),
        if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0) =
        halfLineGreenKernel a b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_killedHalfLineDensity_provider a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
