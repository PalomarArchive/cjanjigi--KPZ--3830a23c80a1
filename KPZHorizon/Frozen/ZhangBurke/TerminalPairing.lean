-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Psi
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.PairingIntegrand
public import PathLaws.Frozen.KH.StationaryOneLevel.PairingKernel
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import PathLaws.Frozen.KH.StationaryOneLevel.Q
public import PathLaws.Frozen.KH.StationaryOneLevel.ReplicaMeasure
import KPZHorizon.Zhang.BurkeAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem terminal_pairing
    {β : PositiveReal} {φ : RealMollifier} (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) :
    ∃ hpair : Integrable (pairingIntegrand (psi φ ε) 1 x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ 1 x y),
      Integrable (fun γ => psi φ ε (y - x - γ) + psi φ ε (x + γ))
        (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
      pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x y ⟨psi φ ε, hpair⟩ =
        ∫ γ, psi φ ε (y - x - γ) + psi φ ε (x + γ)
          ∂Q M ⟨ε.val, ε.property.le⟩ x 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.terminal_pairing_provider M ε x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
