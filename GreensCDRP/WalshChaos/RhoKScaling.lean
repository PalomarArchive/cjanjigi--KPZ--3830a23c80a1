module

public import GreensCDRP.Frozen.Assumptions.RhoK
import GreensCDRP.WalshChaos.HeatKernelTransforms
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Run 072 item law_L4d: parabolic scaling of the chaos kernel

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 072 (drafting), audited in Run 074 (intake audit IK)
-/

public section

namespace GreensCDRP

theorem rhoK_parabolic_scaling (k : ℕ) (s y t x l : ℝ) (hl : 0 < l)
    (p : Fin k → ℝ × ℝ) :
    l ^ (k + 1) * rhoK k (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
      (fun i => (l ^ 2 * (p i).1, l * (p i).2)) = rhoK k s y t x p := by
  induction k generalizing s y t x with
  | zero =>
    have h0 : ∀ (a b c d : ℝ) (q : Fin 0 → ℝ × ℝ),
        rhoK 0 a b c d q = heat (c - a) (d - b) := by
      intro a b c d q
      delta rhoK
      simp [Fin.snoc]
    rw [h0, h0, pow_one, ← mul_sub, ← mul_sub]
    exact heat_parabolic_scaling l (t - s) (x - y) hl
  | succ k ih =>
    induction p using Fin.snocCases with
    | snoc p a =>
      rcases a with ⟨u, z⟩
      let F : ℝ × ℝ → ℝ × ℝ := fun a => (l ^ 2 * a.1, l * a.2)
      have hm : (fun i => (l ^ 2 * (Fin.snoc (α := fun _ => ℝ × ℝ) p (u, z) i).1,
          l * (Fin.snoc (α := fun _ => ℝ × ℝ) p (u, z) i).2)) =
          Fin.snoc (fun i => (l ^ 2 * (p i).1, l * (p i).2))
            (l ^ 2 * u, l * z) := Fin.comp_snoc F p (u, z)
      rw [hm, rhoK_succ_snoc, rhoK_succ_snoc]
      calc
        _ = (l * heat (l ^ 2 * t - l ^ 2 * u) (l * x - l * z)) *
            (l ^ (k + 1) * rhoK k (l ^ 2 * s) (l * y) (l ^ 2 * u) (l * z)
              (fun i => (l ^ 2 * (p i).1, l * (p i).2))) := by
          rw [pow_succ]
          ring
        _ = _ := by
          rw [← mul_sub, ← mul_sub, heat_parabolic_scaling l (t - u) (x - z) hl, ih]

theorem normalized_rhoK_parabolic_scaling (k : ℕ) (s y t x l : ℝ) (hl : 0 < l)
    (p : Fin k → ℝ × ℝ) :
    l ^ k * (rhoK k (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
      (fun i => (l ^ 2 * (p i).1, l * (p i).2)) /
      heat (l ^ 2 * t - l ^ 2 * s) (l * x - l * y)) =
      rhoK k s y t x p / heat (t - s) (x - y) := by
  have hh := heat_parabolic_scaling l (t - s) (x - y) hl
  rw [mul_sub, mul_sub] at hh
  rw [← rhoK_parabolic_scaling k s y t x l hl p, ← hh, pow_succ l k]
  rw [show l ^ k * l *
      rhoK k (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
        (fun i => (l ^ 2 * (p i).1, l * (p i).2)) =
      l * (l ^ k * rhoK k (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
        (fun i => (l ^ 2 * (p i).1, l * (p i).2))) by ring,
    mul_div_mul_left _ _ (ne_of_gt hl)]
  exact (mul_div_assoc _ _ _).symm

end GreensCDRP

end
