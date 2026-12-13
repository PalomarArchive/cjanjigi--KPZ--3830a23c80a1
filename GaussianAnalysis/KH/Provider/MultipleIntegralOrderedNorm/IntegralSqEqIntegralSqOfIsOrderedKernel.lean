module

public import GaussianAnalysis.MultipleIntegral.OrderedNorm

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

/-- H equation `eq:Ikfbd` and preceding orthogonality, corrected by KH-E28. -/
theorem integral_sq_eq_integral_sq_of_is_ordered_kernel_provider {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (τ : T → ℝ) (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (hf : is_ordered_kernel μ τ k f) :
    Integrable (fun q => (f : (Fin k → T) → ℝ) q ^ 2)
        (Measure.pi (fun _ : Fin k => μ)) ∧
      Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P =
        ∫ q, (f : (Fin k → T) → ℝ) q ^ 2 ∂Measure.pi (fun _ : Fin k => μ) :=
by
  exact integral_sq_eq_integral_sq_of_is_ordered_kernel_core μ hμ P W hW k I hI τ f hf

end GaussianAnalysis.MultipleIntegral

end
