module

public import GaussianAnalysis.Transform.Pullback
public import GaussianAnalysis.MultipleIntegral.Uniqueness
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralAffineMap.ParameterPowerMap
public import GaussianAnalysis.Frozen.KH.MultipleIntegralAffineMap.PullbackNoise

@[expose] public section

open MeasureTheory
open GaussianAnalysis.MultipleIntegral

namespace GaussianAnalysis.Transform

/-- A measure-scaling equivalence transports white noise and all multiple integrals on
that same noise, with the square-root Jacobian per coordinate. Source: H, WNtrans;
KH-E46 convention. Uniqueness extends the elementary product rule by density. -/
theorem exists_multipleIntegral_measureScaling_transport_core {T Ω : Type*}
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
by
  -- WNtrans: transport the elementary products with the square-root Jacobian.
  obtain ⟨S, U, hS, hU, hnoise, htransport⟩ :=
    exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback μ P W hW F d hd hF
  refine ⟨S, U, hS, hU, hnoise, ?_⟩
  intro k I hI
  have hcomp := htransport k I hI
  refine ⟨hcomp, ?_⟩
  intro J hJ
  -- Density of off-diagonal products identifies the continuous extensions.
  have hunique : J = I.comp (U k).toContinuousLinearMap :=
    isOffDiagonalMultipleWienerIntegral_unique μ hμ P (pullbackNoise μ W S) k
      J (I.comp (U k).toContinuousLinearMap) hJ hcomp
  intro f
  have heq : J f = I (U k f) := congrArg (fun L => L f) hunique
  exact ⟨heq, Filter.Eventually.of_forall (fun ω => congrArg (fun g : Lp ℝ 2 P => g ω) heq)⟩

end GaussianAnalysis.Transform

end
