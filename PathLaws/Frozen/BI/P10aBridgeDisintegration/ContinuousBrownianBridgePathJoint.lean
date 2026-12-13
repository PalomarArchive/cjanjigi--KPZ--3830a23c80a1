-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegrationAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem continuous_brownianBridgePath_joint
    {s t : ℝ} (h : s < t) :
    Continuous (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) =>
      brownianBridgePath h p.1.1 p.1.2 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.continuous_brownianBridgePath_joint_provider h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
