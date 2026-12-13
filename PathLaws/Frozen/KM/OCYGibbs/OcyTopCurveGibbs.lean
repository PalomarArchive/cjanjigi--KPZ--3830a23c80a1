-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import PathLaws.Frozen.KM.OCYGibbs.ConditionalTopLaw
public import PathLaws.Frozen.KM.OCYGibbs.IsTopBridgeTilt
public import PathLaws.Provider.KM.OCYGibbs.OcyTopCurveGibbs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

theorem ocy_top_curve_gibbs (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᵐ w ∂brownianInputLaw N W,
      is_top_bridge_tilt N a b ha hab W (T.1 w)
        (conditionalTopLaw N a b ha T W w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.ocy_top_curve_gibbs_provider N T W hW a b ha hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
