module

public import GreensCDRP.Continuity.KCGridStep
import Mathlib.Tactic

/-!
# KC-07b: increments between grid points are bounded by axis-edge maxima

Interface of helper item KC-07b.
-/

public section

namespace GreensCDRP

open scoped ENNReal

theorem edist_le_sum_natDist_mul {E : Type*} [PseudoEMetricSpace E] {m : ℕ} {δ : ℝ}
    (l : Fin (m + 2) → ℕ) (f : (Fin (m + 2) → ℝ) → E) (η : Fin (m + 2) → ℝ≥0∞)
    (hη : ∀ i k, kcPt m l k ∈ kolmogorovChentsovIndexSet m δ →
      kcPt m l (Function.update k i (k i + 1)) ∈ kolmogorovChentsovIndexSet m δ →
      edist (f (kcPt m l k)) (f (kcPt m l (Function.update k i (k i + 1)))) ≤ η i)
    {k k' : Fin (m + 2) → ℕ} (hk : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ)
    (hk' : kcPt m l k' ∈ kolmogorovChentsovIndexSet m δ) :
    edist (f (kcPt m l k)) (f (kcPt m l k')) ≤ ∑ i, (Nat.dist (k i) (k' i) : ℝ≥0∞) * η i :=
by
  classical
  generalize hn : ∑ i, Nat.dist (k i) (k' i) = n
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases heq : k = k'
    · subst k'
      simp
    · obtain ⟨i, k'', hstep, hmem, hdist⟩ := kc_grid_step l hk hk' heq
      have hsum : (∑ j, Nat.dist (k'' j) (k' j)) + 1 = n := by
        rw [← hn]
        calc
          _ = ∑ j, (Nat.dist (k'' j) (k' j) + if j = i then 1 else 0) := by
            rw [Finset.sum_add_distrib]
            simp
          _ = _ := Finset.sum_congr rfl (fun j _ => hdist j)
      have hlt : (∑ j, Nat.dist (k'' j) (k' j)) < n := by omega
      have hrec := ih _ hlt hmem rfl
      have hedge : edist (f (kcPt m l k)) (f (kcPt m l k'')) ≤ η i := by
        rcases hstep with h | h
        · subst k''
          exact hη i k hk hmem
        · rw [h, edist_comm]
          exact hη i k'' hmem (by simpa only [← h] using hk)
      have hweight : η i + ∑ j, (Nat.dist (k'' j) (k' j) : ℝ≥0∞) * η j =
          ∑ j, (Nat.dist (k j) (k' j) : ℝ≥0∞) * η j := by
        calc
          _ = ∑ j, ((Nat.dist (k'' j) (k' j) : ℝ≥0∞) * η j +
              (if j = i then η j else 0)) := by
            rw [Finset.sum_add_distrib]
            simp [add_comm]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j _
            have hj := congrArg (fun a : ℕ => (a : ℝ≥0∞)) (hdist j)
            push_cast at hj
            rw [← hj, add_mul]
            split_ifs <;> simp_all
      exact (edist_triangle _ _ _).trans ((add_le_add hedge hrec).trans_eq hweight)

end GreensCDRP

end
