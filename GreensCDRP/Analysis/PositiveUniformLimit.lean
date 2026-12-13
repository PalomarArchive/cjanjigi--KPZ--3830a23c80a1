module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib

/-!
# Positive locally uniform limits

Helper item Q19a of the Run 028 ICM/CICM blueprint (revision 2, module P, first part). If `f_n`
and `1 / f_n` are uniformly Cauchy on every window, with `f_n > 0` continuous, then `f_n` has a
continuous limit `F > 0`, and `1 / f_n → 1 / F`, uniformly on every window. Positivity comes from
`F · H = 1` and `F ≥ 0`, where `H` is the limit of `1 / f_n` (slip L2).
-/

public section

namespace GreensCDRP

open Filter

/-- P1 (slip L2): a positive continuous limit of `f_n`, with `1 / f_n → 1 / F` on every window. -/
theorem exists_pos_limit_of_uniformCauchySeqOn {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hpos : ∀ n x, 0 < f n x)
    (hu : ∀ m : ℕ, UniformCauchySeqOn f atTop (Set.Icc (-(m + 1 : ℝ)) (m + 1)))
    (hv : ∀ m : ℕ, UniformCauchySeqOn (fun n x => 1 / f n x) atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1))) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x, 0 < F x) ∧
      (∀ m : ℕ, TendstoUniformlyOn f F atTop (Set.Icc (-(m + 1 : ℝ)) (m + 1))) ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun n x => 1 / f n x) (fun x => 1 / F x) atTop
        (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
  have hwindow : ∀ x : ℝ, ∃ m : ℕ, -(m + 1 : ℝ) < x ∧ x < (m + 1 : ℝ) := by
    intro x
    refine ⟨⌈|x|⌉₊, ?_⟩
    have hceil := Nat.le_ceil |x|
    have hleft := neg_abs_le x
    have hright := le_abs_self x
    constructor <;> linarith only [hceil, hleft, hright]
  have hfpoint : ∀ x : ℝ, ∃ a : ℝ, Tendsto (fun n => f n x) atTop (nhds a) := by
    intro x
    obtain ⟨m, hm⟩ := hwindow x
    exact cauchySeq_tendsto_of_complete ((hu m).cauchySeq ⟨hm.1.le, hm.2.le⟩)
  have hhpoint : ∀ x : ℝ, ∃ a : ℝ, Tendsto (fun n => 1 / f n x) atTop (nhds a) := by
    intro x
    obtain ⟨m, hm⟩ := hwindow x
    exact cauchySeq_tendsto_of_complete ((hv m).cauchySeq ⟨hm.1.le, hm.2.le⟩)
  choose F hF using hfpoint
  choose H hH using hhpoint
  have hFu : ∀ m : ℕ, TendstoUniformlyOn f F atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    intro m
    exact (hu m).tendstoUniformlyOn_of_tendsto (fun x _ => hF x)
  have hHu : ∀ m : ℕ, TendstoUniformlyOn (fun n x => 1 / f n x) H atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    intro m
    exact (hv m).tendstoUniformlyOn_of_tendsto (fun x _ => hH x)
  have hcontinuous : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := hwindow x
    exact ((hFu m).continuousOn (Frequently.of_forall fun n => (hc n).continuousOn)).continuousAt
      (Icc_mem_nhds hm.1 hm.2)
  have hprod : ∀ x, F x * H x = 1 := by
    intro x
    have hconstant : (fun n => f n x * (1 / f n x)) = (fun _ : ℕ => (1 : ℝ)) := by
      funext n
      exact mul_one_div_cancel (ne_of_gt (hpos n x))
    have hlimit : Tendsto (fun n => f n x * (1 / f n x)) atTop (nhds (1 : ℝ)) := by
      rw [hconstant]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ((hF x).mul (hH x)) hlimit
  have hpositive : ∀ x, 0 < F x := by
    intro x
    have hnonneg : 0 ≤ F x := ge_of_tendsto' (hF x) (fun n => (hpos n x).le)
    have hne : F x ≠ 0 := by
      intro hz
      have hp := hprod x
      rw [hz, zero_mul] at hp
      exact zero_ne_one hp
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hreciprocal : H = (fun x => 1 / F x) := by
    funext x
    exact eq_one_div_of_mul_eq_one_right (hprod x)
  refine ⟨F, hcontinuous, hpositive, hFu, ?_⟩
  rw [← hreciprocal]
  exact hHu

end GreensCDRP

end
