-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Reference
import KPZHorizon.Zhang.Model

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem compact_uniform_tails {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K → ∀ q : ℝ, 0 < q →
      (∀ (ε : ℝ≥0) (x : ℝ), ε.val < 1 → x ∈ K →
        Integrable (fun γ => Real.exp (q * β.val *
          hamiltonian (environment M ε) x 0 γ)) (reference β 0)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
        ∀ (ε : ℝ≥0) (x : ℝ), ε.val < 1 → x ∈ K →
          (∫ γ in Ioi R, Real.exp (q * β.val *
            hamiltonian (environment M ε) x 0 γ) ∂reference β 0) < δ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.compact_uniform_tails_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
