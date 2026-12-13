-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Z
import KPZHorizon.Zhang.Model

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem first_jump_formula {β : PositiveReal} {φ : RealMollifier} (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (β.val *
      (environment M ε 1 (x + t) + environment M ε 0 (x + t) -
        environment M ε 0 x - t))) (Ioi 0) ∧
    Z M ε x 0 = ∫ t in Ioi 0, Real.exp (β.val *
      (environment M ε 1 (x + t) + environment M ε 0 (x + t) -
        environment M ε 0 x - t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.first_jump_formula_provider M ε x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
