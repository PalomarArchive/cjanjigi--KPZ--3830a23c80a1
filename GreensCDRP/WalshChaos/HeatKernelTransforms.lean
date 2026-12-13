module

public import GreensCDRP.Frozen.Assumptions.RhoK
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Run 072 item law_L4a: shift and scaling of the heat kernel

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 072 (drafting), audited in Run 074 (intake audit IK)
-/

public section

namespace GreensCDRP

theorem heat_shear (t x ν : ℝ) :
    heat t (x + ν * t) = Real.exp (-ν * x - ν ^ 2 * t / 2) * heat t x := by
  by_cases ht : 0 < t
  · have he : -(x + ν * t) ^ 2 / (2 * t) =
        (-ν * x - ν ^ 2 * t / 2) + -(x ^ 2) / (2 * t) := by
      field_simp
      ring
    simp only [heat]
    rw [he, Real.exp_add]
    ring
  · simp [heat, ht]

theorem heat_parabolic_scaling (l t x : ℝ) (hl : 0 < l) :
    l * heat (l ^ 2 * t) (l * x) = heat t x := by
  by_cases ht : 0 < t
  · have hlt : 0 < l ^ 2 * t := mul_pos (sq_pos_of_pos hl) ht
    have hs : Real.sqrt (2 * Real.pi * (l ^ 2 * t)) =
        l * Real.sqrt (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (l ^ 2 * t) = l ^ 2 * (2 * Real.pi * t) by ring,
        Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq_eq_abs, abs_of_pos hl]
    have he : -((l * x) ^ 2) / (2 * (l ^ 2 * t)) = -(x ^ 2) / (2 * t) := by
      field_simp
    simp only [heat, hs, he, mul_inv_rev]
    rw [Set.indicator_of_mem (show l ^ 2 * t ∈ Set.Ioi (0 : ℝ) from hlt),
      Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
    field_simp
  · have hlt : ¬0 < l ^ 2 * t := by nlinarith [sq_pos_of_pos hl]
    simp [heat, ht, hlt]

theorem rhoK_shift (k : ℕ) (s y t x u z : ℝ)
    (p : Fin k → ℝ × ℝ) :
    rhoK k (s + u) (y + z) (t + u) (x + z)
      (fun i => ((p i).1 + u, (p i).2 + z)) = rhoK k s y t x p := by
  let F : ℝ × ℝ → ℝ × ℝ := fun a => (a.1 + u, a.2 + z)
  have hq : Fin.cons (s + u, y + z)
      (Fin.snoc (fun i => ((p i).1 + u, (p i).2 + z)) (t + u, x + z)) =
      F ∘ Fin.cons (s, y) (Fin.snoc p (t, x)) := by
    rw [Fin.comp_cons, Fin.comp_snoc]
    rfl
  unfold rhoK
  rw [hq]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, F]
  congr 1 <;> ring

end GreensCDRP

end
