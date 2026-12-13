-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import PathLaws.Frozen.KM.OCYGibbs.IsStochasticallyDominated
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.ConditionalTopLaw
public import PathLaws.Frozen.KM.OCYGibbs.FreeTopBridge
public import PathLaws.Provider.KM.OCYGibbs.OcyFirstCurveDominatesFreeBridge

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

theorem ocy_first_curve_dominates_free_bridge (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᵐ w ∂brownianInputLaw N W,
      PathLaws.is_stochastically_dominated
        (freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))
        (conditionalTopLaw N a b ha T W w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.ocy_first_curve_dominates_free_bridge_provider N T W hW a b ha hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
