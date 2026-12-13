module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positivity of the Kolmogorov–Chentsov denominator

The coordinate-power denominator in `kolm-c-4` is positive off the diagonal.
-/

@[expose] public section

namespace GreensCDRP

/-- The denominator in `kolm-c-4` is positive for distinct coordinate vectors.
The differing coordinate contributes a positive term for every real exponent. -/
theorem kc_denominator_pos {ι : Type*} [Fintype ι] {r s : ι → ℝ}
    (hrs : r ≠ s) (σ : ι → ℝ) : 0 < ∑ i, |s i - r i| ^ σ i := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hrs)
  apply Finset.sum_pos' (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _⟩

end GreensCDRP

end
