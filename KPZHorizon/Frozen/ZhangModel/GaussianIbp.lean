-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.ExponentialMixture.HasMalliavinDerivative
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import KPZHorizon.Frozen.ZhangModel.OneLevelNoise
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.ModelIBP

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem gaussian_ibp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : OneLevelNoise → Ω → ℝ) (hW : IsIsonormalProcess μ W)
    (f : Ω → ℝ) (Df : Ω → OneLevelNoise)
    (hf : GaussianSobolev.has_malliavin_derivative μ W f Df) (h : OneLevelNoise) :
    ∃ D : Fin 2 → ℝ → Ω → ℝ,
      (∀ i, AEMeasurable (fun z : ℝ × Ω => D i z.1 z.2) (volume.prod μ)) ∧
      (∀ i, ∀ᵐ sample ∂μ, (Df sample i : ℝ → ℝ) =ᵐ[volume] fun y => D i y sample) ∧
      (∀ i, ∀ᵐ y ∂volume, Integrable (D i y) μ) ∧
      (∀ i, Integrable (fun y => (∫ sample, D i y sample ∂μ) * h i y)) ∧
      Integrable (fun sample => f sample * W h sample) μ ∧
      Integrable (fun sample => inner ℝ (Df sample) h) μ ∧
      (∫ sample, f sample * W h sample ∂μ) = ∫ sample, inner ℝ (Df sample) h ∂μ ∧
      (∫ sample, inner ℝ (Df sample) h ∂μ) =
        ∑ i : Fin 2, ∫ y, (∫ sample, D i y sample ∂μ) * h i y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.gaussian_ibp_provider μ W hW f Df hf h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
