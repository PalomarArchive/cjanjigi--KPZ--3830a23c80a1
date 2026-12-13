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

theorem covariance_kernel_limit_off {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (k : Fin 2) (y : ℝ) (I : Set ℝ)
    (hI : IsCompact I) (hIy : y ∉ I) :
    ∃ hpair : ∀ (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) (k : Fin 2),
      Integrable (pairingIntegrand (psi φ ε) k x y)
        (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y),
      (∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError I
        (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
          ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y))
        mollificationLimit (𝓝 0)) ∧
      ∀ p : ℝ, 1 ≤ p →
        (∀ ε : PositiveReal, AEMeasurable (fun M => compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) P ∧
          (∫⁻ M, (compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) ^ p ∂P) < ∞) ∧
        Tendsto (fun ε : PositiveReal => ∫⁻ M, (compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) ^ p ∂P)
          mollificationLimit (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.covariance_kernel_limit_off_provider P hB hind k y I hI hIy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
