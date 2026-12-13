-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.LowerVariables
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.UpperVariables
import KPZHorizon.Zhang.BurkeGaussStein

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem corner_weighted_gaussian {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : Measurable h) (hh0 : ∀ z, 0 ≤ h z) (hhb : ∃ C : ℝ, ∀ z, h z ≤ C) :
    Integrable (fun M => h ((upperVariables M c s t, G M 0 c),
      fun i => lowerVariables M a i.val)) P ∧
    (P.withDensity (fun M => ENNReal.ofReal (h ((upperVariables M c s t, G M 0 c),
      fun i => lowerVariables M a i.val)))).map (fun M => lowerVariables M a j) =
      ENNReal.ofReal (∫ M, h ((upperVariables M c s t, G M 0 c),
        fun i => lowerVariables M a i.val) ∂P) •
      gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.corner_weighted_gaussian_provider P hB hind c s t hst a ha ha0 j h hh hh0 hhb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
