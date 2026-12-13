module

public import GaussianAnalysis.MultipleIntegral.OrderedNorm

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

/-- H equation `eq:Ikfbd` and preceding orthogonality, corrected by KH-E28. -/
theorem integral_sq_le_factorial_mul_integral_sq_provider {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) :
    Integrable (fun q => (f : (Fin k → T) → ℝ) q ^ 2)
        (Measure.pi (fun _ : Fin k => μ)) ∧
      Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P ≤
        (Nat.factorial k : ℝ) *
          ∫ q, (f : (Fin k → T) → ℝ) q ^ 2 ∂Measure.pi (fun _ : Fin k => μ) :=
by
  exact integral_sq_le_factorial_mul_integral_sq_core μ hμ P W hW k I hI f

end GaussianAnalysis.MultipleIntegral

end
