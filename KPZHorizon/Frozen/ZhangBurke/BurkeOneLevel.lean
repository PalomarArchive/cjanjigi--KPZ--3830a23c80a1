-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.BottomProcess
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.TopProcess
import KPZHorizon.Zhang.BurkeOneLevelLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem burke_one_level {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (c : ℝ) :
    IsBrownianReal (fun s M => topProcess M c s) P ∧
    IsBrownianReal (fun s M => bottomProcess M c s) P ∧
    HasLaw (fun M => G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
    IndepFun (fun M => topProcess M c) (fun M => bottomProcess M c) P ∧
    IndepFun (fun M => (topProcess M c, bottomProcess M c)) (fun M => G M 0 c) P ∧
    (∀ᵐ M ∂P, Continuous (topProcess M c) ∧ Continuous (bottomProcess M c)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.burke_one_level_provider P hB hind c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
