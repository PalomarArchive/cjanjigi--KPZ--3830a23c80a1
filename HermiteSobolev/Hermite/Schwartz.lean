module

public import HermiteSobolev.Hermite.SchwartzFormula

/-! Hermite Schwartz representatives in `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

/-- Hermite Schwartz representatives in `sec:WNsetting`. -/
theorem Hermite.exists_unique_schwartz (n : ℕ) :
    ∃! e : SchwartzMap ℝ ℝ, ∀ x, e x = hermite n x := by
  exact exists_unique_hermite_schwartz n

/-- The Hermite Schwartz representatives in `sec:WNsetting`. -/
theorem hermite_schwartz_provider (n : ℕ) :
    ∃! e : SchwartzMap ℝ ℝ, ∀ x, e x = hermite n x := Hermite.exists_unique_schwartz n

end HermiteSobolev
