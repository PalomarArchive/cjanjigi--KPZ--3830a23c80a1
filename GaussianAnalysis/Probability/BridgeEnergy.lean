module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite energy algebra for the centering identity in `lem:BBest`. -/

public section

namespace GaussianAnalysis

open scoped BigOperators

/-- Adding a constant drift to increments with zero sum adds only the drift energy.
This is the finite algebra used for the centering identity in `lem:BBest`. -/
theorem sum_add_drift_sq_div {k : ℕ} (d b : Fin k → ℝ) (c : ℝ)
    (hd : ∀ i, 0 < d i) (hb : (∑ i, b i) = 0) :
    (∑ i, (b i + d i * c) ^ 2 / d i) =
      (∑ i, b i ^ 2 / d i) + c ^ 2 * (∑ i, d i) := by
  -- Expand the energy of each increment using its positive duration.
  have hterm (i : Fin k) :
      (b i + d i * c) ^ 2 / d i = b i ^ 2 / d i + 2 * c * b i + c ^ 2 * d i := by
    field_simp [ne_of_gt (hd i)]
    ring
  -- Sum the expansion and cancel the cross term by the zero-sum premise.
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hb, mul_zero, add_zero]

end GaussianAnalysis
