-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Density
public import PathLaws.Frozen.KH.StationaryOneLevel.FullCutoff
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
import KPZHorizon.Zhang.Model

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem endpoint_tv_converges {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ (k : Fin 2) (K : Set ℝ), IsCompact K →
      (∀ (ε : ℝ≥0) (x : ℝ), x ∈ K →
        Integrable (fun γ => |density M ε x k fullCutoff (zeroTilt β) γ -
          density M 0 x k fullCutoff (zeroTilt β) γ|) (reference β k)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
          (∫ γ, |density M ⟨ε, hε.le⟩ x k fullCutoff (zeroTilt β) γ -
            density M 0 x k fullCutoff (zeroTilt β) γ| ∂reference β k) < δ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.endpoint_tv_converges_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
