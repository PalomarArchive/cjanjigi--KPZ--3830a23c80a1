-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegrationAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem indepFun_brownianBridgePath_terminal
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) :
    IndepFun (brownianBridgePath hT 0 0)
      (fun w : C(ℝ≥0, ℝ) => w T)
      (scaledPathLaw v W : Measure C(ℝ≥0, ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.indepFun_brownianBridgePath_terminal_provider W hW v T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
