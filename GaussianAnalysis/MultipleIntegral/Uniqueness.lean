module

public import GaussianAnalysis.MultipleIntegral.Defs
import GaussianAnalysis.MultipleIntegral.OffDiagonalDensity
import GaussianAnalysis.MultipleIntegral.UniquenessOfDensity

/-!
# Run 080 intake: ga_U

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.MultipleIntegral.Uniqueness`.

Origin: Run 077 (drafting), audited in Run 080 (group GA-D)
-/

public section
namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

theorem isOffDiagonalMultipleWienerIntegral_unique {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I J : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W k J) : I = J := by
  exact isOffDiagonalMultipleWienerIntegral_unique_of_dense μ P W k
    (dense_span_offDiagonal_indicator μ hμ k) I J hI hJ

end GaussianAnalysis
end
