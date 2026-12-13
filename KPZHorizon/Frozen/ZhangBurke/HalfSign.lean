-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.BurkeAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem half_sign (u : ℝ) :
    (1 / 2 : ℝ) * SignType.sign u =
      (if 0 < u then 1 else 0) - 1 / 2 + (if u = 0 then 1 / 2 else 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.half_sign_provider u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
