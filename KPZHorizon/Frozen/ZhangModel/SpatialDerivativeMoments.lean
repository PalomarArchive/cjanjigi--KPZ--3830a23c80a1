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
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.ModelIBPAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem spatial_derivative_moments {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (ε : PositiveReal) (K : Set ℝ) (hK : IsCompact K)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x ∈ K,
      MemLp (fun M => deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x)
        (ENNReal.ofReal p) P ∧
      eLpNorm (fun M => deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x)
        (ENNReal.ofReal p) P ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.spatial_derivative_moments_provider P hB hind ε K hK p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
