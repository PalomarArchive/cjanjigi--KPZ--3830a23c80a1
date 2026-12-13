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

theorem weights_converge {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K → ∀ q : ℝ, 0 < q →
      (∀ (ε : PositiveReal) (x : ℝ), x ∈ K →
        Integrable (fun γ => |Real.exp (q * β.val *
          hamiltonian (environment M ⟨ε.val, ε.property.le⟩) x 0 γ) -
          Real.exp (q * β.val * hamiltonian (environment M 0) x 0 γ)|)
          (reference β 0)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
          (∫ γ, |Real.exp (q * β.val *
            hamiltonian (environment M ⟨ε, hε.le⟩) x 0 γ) -
            Real.exp (q * β.val * hamiltonian (environment M 0) x 0 γ)|
            ∂reference β 0) < δ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.weights_converge_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
