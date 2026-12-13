module

public import GaussianAnalysis.Transform.AffineLp

@[expose] public section

open MeasureTheory
open GaussianAnalysis.MultipleIntegral

namespace GaussianAnalysis.Transform

/-- Transport multiple integrals together with their white noise and square-root
Jacobian factors. Source: H, WNtrans; KH-E46 convention. -/
theorem exists_multipleIntegral_measureScaling_transport_provider {T Ω : Type*}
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
  exact exists_multipleIntegral_measureScaling_transport_core μ hμ P W hW F d hd hF

end GaussianAnalysis.Transform

end
