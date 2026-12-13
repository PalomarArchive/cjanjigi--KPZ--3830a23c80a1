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
import KPZHorizon.Zhang.BurkeProductLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem corner_product_law {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c)
    (h : (Fin p → ℝ) → ℝ) (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ z, |h z| ≤ C)
    (f : Fin m → ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hfb : ∀ j, ∃ C : ℝ, ∀ z, |f j z| ≤ C)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hψb : ∃ C : ℝ, ∀ z, |ψ z| ≤ C) :
    Integrable (fun M => h (upperVariables M c s t)) P ∧
    Integrable (fun M => ψ (G M 0 c)) P ∧
    (∀ j, Integrable (fun M => f j (lowerVariables M a j)) P) ∧
    Integrable (fun M => h (upperVariables M c s t) * ψ (G M 0 c) *
      ∏ j, f j (lowerVariables M a j)) P ∧
    (∫ M, h (upperVariables M c s t) * ψ (G M 0 c) *
      ∏ j, f j (lowerVariables M a j) ∂P) =
      (∫ M, h (upperVariables M c s t) ∂P) * (∫ M, ψ (G M 0 c) ∂P) *
        ∏ j, ∫ M, f j (lowerVariables M a j) ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.corner_product_law_provider P hB hind c s t hst a ha ha0 h hh hhb f hf hfb ψ hψ hψb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
