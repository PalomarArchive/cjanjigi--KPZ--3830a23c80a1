module

public import HermiteSobolev.Hermite.SchwartzFormula

/-! Schwartz creation iterates for `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

/-- Schwartz creation iterates for `sec:WNsetting`. -/
theorem Hermite.exists_ground_schwartz_creation_iterate :
    ∃ e₀ : SchwartzMap ℝ ℝ, (∀ x, e₀ x = groundHermite x) ∧
      ∀ (n : ℕ) (x : ℝ), hermite n x =
        ((Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ •
          (creationSchwartz^[n]) e₀) x := by
  exact hermite_eq_creation_iterate

/-- The Schwartz creation iterates for `sec:WNsetting`. -/
theorem hermite_creation_schwartz_provider :
    ∃ e₀ : SchwartzMap ℝ ℝ, (∀ x, e₀ x = groundHermite x) ∧
      ∀ (n : ℕ) (x : ℝ), hermite n x =
        ((Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ •
          (creationSchwartz^[n]) e₀) x := Hermite.exists_ground_schwartz_creation_iterate

end HermiteSobolev
