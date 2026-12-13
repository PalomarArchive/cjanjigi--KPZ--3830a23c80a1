module

public import HermiteSobolev.Hermite.CompletenessFormula

/-! The Hermite basis input cited in `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

/-- The Hermite basis input cited in `sec:WNsetting`. -/
theorem Hermite.exists_unique_hilbertBasis :
    ∃! b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℝ) =ᵐ[volume] hermite n := by
  exact exists_unique_hermite_hilbertBasis

/-- The Hermite basis input cited in `sec:WNsetting`. -/
theorem hermite_hilbert_basis_provider :
    ∃! b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℝ) =ᵐ[volume] hermite n := Hermite.exists_unique_hilbertBasis

end HermiteSobolev
