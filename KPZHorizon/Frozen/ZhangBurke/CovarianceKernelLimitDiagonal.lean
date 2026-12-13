-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Psi
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.CompactError
public import PathLaws.Frozen.KH.StationaryOneLevel.LimitKernel
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.MollificationLimit
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PairingIntegrand
public import PathLaws.Frozen.KH.StationaryOneLevel.PairingKernel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.ReplicaMeasure
import KPZHorizon.Zhang.Burke

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem covariance_kernel_limit_diagonal {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (k : Fin 2) (J : Set ℝ) (hJ : IsCompact J) :
    ∃ hpair : ∀ (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ),
      Integrable (pairingIntegrand (psi φ ε) k x x)
        (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x x),
      (∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError J
        (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
          ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x))
        mollificationLimit (𝓝 0)) ∧
      ∀ p : ℝ, 1 ≤ p →
        (∀ ε : PositiveReal, AEMeasurable (fun M => compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) P ∧
          (∫⁻ M, (compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) ^ p ∂P) < ∞) ∧
        Tendsto (fun ε : PositiveReal => ∫⁻ M, (compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) ^ p ∂P)
          mollificationLimit (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.covariance_kernel_limit_diagonal_provider P hB hind k J hJ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
