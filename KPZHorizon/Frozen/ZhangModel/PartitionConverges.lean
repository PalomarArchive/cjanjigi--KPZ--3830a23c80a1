-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Z
import KPZHorizon.Zhang.Model

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem partition_converges {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ k : Fin 2, Continuous (fun x => Z M 0 x k) ∧
      ∀ K : Set ℝ, IsCompact K →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
            |Z M ⟨ε, hε.le⟩ x k - Z M 0 x k| < δ) ∧
        ∃ εK c : ℝ, 0 < εK ∧ 0 < c ∧
          ∀ (ε : ℝ≥0) (x : ℝ), ε.val ≤ εK → x ∈ K → c ≤ Z M ε x k :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.partition_converges_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
