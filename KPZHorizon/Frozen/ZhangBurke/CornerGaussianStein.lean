-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerHorizontalPartial
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerTest
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.CornerVariables
public import PathLaws.Frozen.KH.StationaryOneLevel.LowerVariables
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.BurkeGaussStein

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem corner_gaussian_stein {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (test : CornerTest p m) (j : Fin m) :
    Integrable (fun M => lowerVariables M a j * test.val (cornerVariables M c s t a)) P ∧
    Integrable (fun M => cornerHorizontalPartial test j (cornerVariables M c s t a)) P ∧
    (∫ M, lowerVariables M a j * test.val (cornerVariables M c s t a) ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.corner_gaussian_stein_provider P hB hind c s t hst a ha ha0 test j
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
