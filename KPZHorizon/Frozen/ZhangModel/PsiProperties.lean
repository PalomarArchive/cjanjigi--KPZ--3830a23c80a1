-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Psi
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.Theta
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.Model

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem psi_properties (φ : RealMollifier) (ε : PositiveReal) :
    (∀ r : ℝ, IntervalIntegrable (φ.rescale ε) volume 0 r) ∧
    (∀ r : ℝ, Integrable (fun z => theta φ ε (r - z) * φ.rescale ε z)) ∧
    (∀ r : ℝ, psi φ ε r = ∫ z, theta φ ε (r - z) * φ.rescale ε z) ∧
    Function.Odd (theta φ ε) ∧ Function.Odd (psi φ ε) ∧
    (∀ r : ℝ, |psi φ ε r| ≤ 1 / 2) ∧ psi φ ε 0 = 0 ∧
    (∀ r : ℝ, 2 * φ.radius * ε.val < |r| →
      psi φ ε r = (1 / 2) * SignType.sign r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.psi_properties_provider φ ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
