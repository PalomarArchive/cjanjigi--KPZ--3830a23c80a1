module

public import GreensCDRP.Frozen.Assumptions.RhoK
import GreensCDRP.WalshChaos.HeatKernelTransforms
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Run 072 item law_L4c: shear of the chaos kernel

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 072 (drafting), audited in Run 074 (intake audit IK)
-/

public section

namespace GreensCDRP

theorem rhoK_shear (k : ℕ) (s y t x r ν : ℝ)
    (p : Fin k → ℝ × ℝ) :
    rhoK k s (y + ν * (s - r)) t (x + ν * (t - r))
      (fun i => ((p i).1, (p i).2 + ν * ((p i).1 - r))) =
      Real.exp (-ν * (x - y) - ν ^ 2 * (t - s) / 2) * rhoK k s y t x p := by
  induction k generalizing s y t x with
  | zero =>
    have h0 : ∀ (a b c d : ℝ) (q : Fin 0 → ℝ × ℝ),
        rhoK 0 a b c d q = heat (c - a) (d - b) := by
      intro a b c d q
      delta rhoK
      simp [Fin.snoc]
    rw [h0, h0, show x + ν * (t - r) - (y + ν * (s - r)) =
      x - y + ν * (t - s) by ring, heat_shear]
  | succ k ih =>
    induction p using Fin.snocCases with
    | snoc p a =>
      rcases a with ⟨u, z⟩
      let F : ℝ × ℝ → ℝ × ℝ := fun a => (a.1, a.2 + ν * (a.1 - r))
      have hm : (fun i => ((Fin.snoc (α := fun _ => ℝ × ℝ) p (u, z) i).1,
          (Fin.snoc (α := fun _ => ℝ × ℝ) p (u, z) i).2 +
            ν * ((Fin.snoc (α := fun _ => ℝ × ℝ) p (u, z) i).1 - r))) =
          Fin.snoc (fun i => ((p i).1, (p i).2 + ν * ((p i).1 - r)))
            (u, z + ν * (u - r)) := Fin.comp_snoc F p (u, z)
      rw [hm, rhoK_succ_snoc, rhoK_succ_snoc, ih]
      rw [show x + ν * (t - r) - (z + ν * (u - r)) =
        x - z + ν * (t - u) by ring, heat_shear]
      calc
        _ = (Real.exp (-ν * (x - z) - ν ^ 2 * (t - u) / 2) *
            Real.exp (-ν * (z - y) - ν ^ 2 * (u - s) / 2)) *
            (heat (t - u) (x - z) * rhoK k s y u z p) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring

theorem normalized_rhoK_shear (k : ℕ) (s y t x r ν : ℝ)
    (p : Fin k → ℝ × ℝ) :
    rhoK k s (y + ν * (s - r)) t (x + ν * (t - r))
      (fun i => ((p i).1, (p i).2 + ν * ((p i).1 - r))) /
      heat (t - s) ((x + ν * (t - r)) - (y + ν * (s - r))) =
      rhoK k s y t x p / heat (t - s) (x - y) := by
  rw [rhoK_shear, show x + ν * (t - r) - (y + ν * (s - r)) =
    x - y + ν * (t - s) by ring, heat_shear]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

end GreensCDRP

end
