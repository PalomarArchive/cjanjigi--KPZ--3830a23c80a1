-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralAffineMap.ParameterPowerMap
public import GaussianAnalysis.Frozen.KH.MultipleIntegralAffineMap.PullbackNoise
import GaussianAnalysis.KH.Provider.MultipleIntegralAffineMap.ExistsMultipleIntegralMeasureScalingTransport

@[expose] public section

open MeasureTheory
open GaussianAnalysis.MultipleIntegral

namespace GaussianAnalysis.Transform

theorem exists_multipleIntegral_measureScaling_transport {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (F : T ≃ᵐ T) (d : ℝ) (hd : 0 < d)
    (hF : μ.map F = ENNReal.ofReal (d⁻¹) • μ) :
    ∃ (S : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
      (U : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →ₗᵢ[ℝ]
        Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))),
      (∀ f, (S f : T → ℝ) =ᵐ[μ]
        fun q => Real.sqrt d * (f : T → ℝ) (F q)) ∧
      (∀ k f, (U k f : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        fun q => (Real.sqrt d) ^ k *
          (f : (Fin k → T) → ℝ) (parameterPowerMap F k q)) ∧
      IsWhiteNoise μ P (pullbackNoise μ W S) ∧
      ∀ (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P),
        IsOffDiagonalMultipleWienerIntegral μ P W k I →
        IsOffDiagonalMultipleWienerIntegral μ P (pullbackNoise μ W S) k
          (I.comp (U k).toContinuousLinearMap) ∧
        ∀ J : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P,
          IsOffDiagonalMultipleWienerIntegral μ P (pullbackNoise μ W S) k J →
          ∀ f, J f = I (U k f) ∧
            (J f : Ω → ℝ) =ᵐ[P] (I (U k f) : Ω → ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.Transform.exists_multipleIntegral_measureScaling_transport_provider μ hμ P W hW F d hd hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.Transform

end
-- FROZEN_ANCHOR_SUFFIX_END
