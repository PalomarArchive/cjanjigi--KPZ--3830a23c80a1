-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Q
import KPZHorizon.Zhang.ModelIBPAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem mollified_spatial_derivative {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (ε : PositiveReal) :
    ∀ᵐ M ∂P, ContDiff ℝ 1 (fun x => F M ⟨ε.val, ε.property.le⟩ x 0) ∧
      ∀ x : ℝ,
        Integrable (fun γ => noise M ε 1 (x + γ) +
          noise M ε 0 (x + γ) - noise M ε 0 x)
          (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
        HasDerivAt (fun u => F M ⟨ε.val, ε.property.le⟩ u 0)
          (∫ γ, noise M ε 1 (x + γ) + noise M ε 0 (x + γ) - noise M ε 0 x
            ∂Q M ⟨ε.val, ε.property.le⟩ x 0) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.mollified_spatial_derivative_provider P hB hind ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
