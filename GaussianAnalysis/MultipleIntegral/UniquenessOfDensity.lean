module

public import GaussianAnalysis.MultipleIntegral.Defs

/-!
# Run 080 intake: ga_U0

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.MultipleIntegral.UniquenessOfDensity`.

Origin: Run 077 (drafting), audited in Run 080 (group GA-D)
-/

public section
namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

theorem isOffDiagonalMultipleWienerIntegral_unique_of_dense {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (hD : Dense (Submodule.span ℝ
      {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
        ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, μ (A i) ≠ ∞)
          (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
          Pairwise (Function.onFun Disjoint A) ∧
          g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} :
      Set (Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))))
    (I J : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W k J) : I = J := by
  apply ContinuousLinearMap.ext_on hD
  rintro g ⟨A, hA, hAf, hAp, hdisj, rfl⟩
  apply Lp.ext
  exact (hI A hA hAf hAp hdisj).trans (hJ A hA hAf hAp hdisj).symm

end GaussianAnalysis
end
