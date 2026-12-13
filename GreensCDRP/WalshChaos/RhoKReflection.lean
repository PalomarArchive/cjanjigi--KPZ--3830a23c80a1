module

public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.Order.Fin.Basic
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-!
# Run 072 item law_L4b: reflections of the chaos kernel

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 072 (drafting), audited in Run 074 (intake audit IK)
-/

public section

namespace GreensCDRP

theorem rhoK_space_reflection (k : ℕ) (s y t x : ℝ)
    (p : Fin k → ℝ × ℝ) :
    rhoK k s (-y) t (-x) (fun i => ((p i).1, -(p i).2)) = rhoK k s y t x p := by
  let F : ℝ × ℝ → ℝ × ℝ := fun a => (a.1, -a.2)
  have hq : Fin.cons (s, -y) (Fin.snoc (fun i => ((p i).1, -(p i).2)) (t, -x)) =
      F ∘ Fin.cons (s, y) (Fin.snoc p (t, x)) := by
    rw [Fin.comp_cons, Fin.comp_snoc]
    rfl
  unfold rhoK
  rw [hq]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, F]
  simp only [neg_sub_neg]
  exact heat_sub_comm _ _ _

theorem rhoK_time_reflection_reverse (k : ℕ) (s y t x : ℝ)
    (p : Fin k → ℝ × ℝ) :
    rhoK k (-t) x (-s) y (fun i => (-(p i.rev).1, (p i.rev).2)) =
      rhoK k s y t x p := by
  let F : ℝ × ℝ → ℝ × ℝ := fun a => (-a.1, a.2)
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  have hq : Fin.cons (-t, x)
      (Fin.snoc (fun i => (-(p i.rev).1, (p i.rev).2)) (-s, y)) =
      F ∘ (q ∘ Fin.rev) := by
    dsimp only [q]
    rw [Fin.cons_comp_rev, Fin.snoc_comp_rev, Fin.comp_snoc, Fin.comp_cons,
      Fin.cons_snoc_eq_snoc_cons]
    rfl
  unfold rhoK
  rw [hq]
  change (∏ i : Fin (k + 1),
    heat ((F (q i.succ.rev)).1 - (F (q i.castSucc.rev)).1)
      ((F (q i.succ.rev)).2 - (F (q i.castSucc.rev)).2)) = _
  simp only [Fin.rev_succ, Fin.rev_castSucc]
  calc
    _ = ∏ i : Fin (k + 1), heat ((q i.rev.succ).1 - (q i.rev.castSucc).1)
        ((q i.rev.succ).2 - (q i.rev.castSucc).2) := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [F]
      rw [show -(q i.rev.castSucc).1 - -(q i.rev.succ).1 =
        (q i.rev.succ).1 - (q i.rev.castSucc).1 by ring]
      exact heat_sub_comm _ _ _
    _ = _ := Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)

end GreensCDRP

end
