module

public import GaussianAnalysis.MultipleIntegral.OrderedNorm

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

/-- H equation `eq:Ikfbd` and preceding orthogonality, corrected by KH-E28. -/
theorem integral_mul_eq_zero_of_ne_provider {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k j : ℕ) (hkj : k ≠ j)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (J : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W j J)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ))) :
    Integrable (fun ω => (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω) P ∧
      ∫ ω, (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω ∂P = 0 :=
by
  exact integral_mul_eq_zero_of_ne_core μ hμ P W hW k j hkj I J hI hJ f g

end GaussianAnalysis.MultipleIntegral

end
