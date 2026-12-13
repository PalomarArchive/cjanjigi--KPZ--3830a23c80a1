module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# A finite doubly stochastic contraction

This is the finite real calculation used in the proof of the sharp HCIZ
derivative estimate: a nonnegative matrix whose row and column sums are one
contracts the squared Euclidean norm. The proof does not identify the HCIZ
mixed Hessian or establish its nonnegativity and sum identities.
-/

public section

open scoped BigOperators

namespace MultilineGreen

/-- A finite real doubly stochastic matrix contracts the sum of squares. -/
theorem sum_sq_mulVec_le {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (v : ι → ℝ)
    (h_nonneg : ∀ i j, 0 ≤ A i j)
    (h_rows : ∀ i, ∑ j, A i j = 1)
    (h_cols : ∀ j, ∑ i, A i j = 1) :
    ∑ i, (∑ j, A i j * v j) ^ 2 ≤ ∑ j, v j ^ 2 := by
  classical
  have h_row (i : ι) :
      (∑ j, A i j * v j) ^ 2 ≤ ∑ j, A i j * v j ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := fun j => A i j * v j)
      (f := fun j => A i j)
      (g := fun j => A i j * v j ^ 2)
      Finset.univ
      (fun j _ => h_nonneg i j)
      (fun j _ => mul_nonneg (h_nonneg i j) (sq_nonneg (v j)))
      (fun j _ => le_of_eq (by ring))
    simpa only [h_rows i, one_mul] using h
  calc
    ∑ i, (∑ j, A i j * v j) ^ 2
        ≤ ∑ i, ∑ j, A i j * v j ^ 2 :=
      Finset.sum_le_sum (fun i _ => h_row i)
    _ = ∑ j, (∑ i, A i j) * v j ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ j, v j ^ 2 := by
      exact Finset.sum_congr rfl (fun j _ => by rw [h_cols j, one_mul])

end MultilineGreen
