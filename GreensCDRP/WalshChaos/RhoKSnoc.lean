module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.RhoK
import Mathlib.Order.Fin.Tuple
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# X7: the last factor of `ρ_{k+1}`, and the support of `ρ_k`

Interface of helper item X7 (Run 035 plan, revision 2.1, §4.3). Appending the time-space point
`(r, z)` as the last pair of `ρ_{k+1}(· | s, y; t, x)` splits off the factor `ρ(t − r, x − z)`,
and `ρ_k(t_{1:k}, x_{1:k} | s, y; t, x)` is nonnegative, and positive exactly when
`s < t_1 < ⋯ < t_k < t` (`s < t` when `k = 0`).
-/

@[expose] public section

namespace GreensCDRP

private theorem strictMono_snoc_iff {k : ℕ} (f : Fin k → ℝ) (t : ℝ) :
    StrictMono (Fin.snoc f t) ↔ StrictMono f ∧ ∀ i, f i < t := by
  constructor
  · intro h
    constructor
    · intro a b hab
      simpa using h (Fin.castSucc_lt_castSucc_iff.mpr hab)
    · intro i
      simpa using h i.castSucc_lt_last
  · rintro ⟨h, ht⟩ a b hab
    induction a using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last b) hab)
    | cast a =>
      induction b using Fin.lastCases with
      | last => simpa using ht a
      | cast b => simpa using h (Fin.castSucc_lt_castSucc_iff.mp hab)

/-- `ρ_{k+1}(p, (r, z) | s, y; t, x) = ρ(t − r, x − z) ρ_k(p | s, y; r, z)` (`eq:SHEchaos`). -/
theorem rhoK_succ_snoc (k : ℕ) (s y t x r z : ℝ) (p : Fin k → ℝ × ℝ) :
    rhoK (k + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) p (r, z)) =
      heat (t - r) (x - z) * rhoK k s y r z p := by
  unfold rhoK
  simp only
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, ← Fin.succ_last, Fin.cons_succ,
      Fin.snoc_last]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- `ρ_k ≥ 0` (`eq:SHEchaos`). -/
theorem rhoK_nonneg (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) : 0 ≤ rhoK k s y t x p := by
  unfold rhoK
  exact Finset.prod_nonneg fun _ _ => HeatKernel.heat_nonneg _ _

/-- `ρ_k(p | s, y; t, x) > 0` exactly when the times `s, t_1, …, t_k, t` increase strictly (`eq:SHEchaos`). -/
theorem rhoK_pos_iff (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) :
    0 < rhoK k s y t x p ↔
      s < t ∧ StrictMono (fun i => (p i).1) ∧ ∀ i, (p i).1 ∈ Set.Ioo s t := by
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  have hp : 0 < rhoK k s y t x p ↔ ∀ i : Fin (k + 1),
      0 < heat ((q i.succ).1 - (q i.castSucc).1)
        ((q i.succ).2 - (q i.castSucc).2) := by
    constructor
    · intro h i
      have hn := (Finset.prod_ne_zero_iff.mp (ne_of_gt h)) i (Finset.mem_univ i)
      exact lt_of_le_of_ne (HeatKernel.heat_nonneg _ _) (Ne.symm hn)
    · intro h
      exact Finset.prod_pos fun i _ => h i
  rw [hp]
  simp_rw [HeatKernel.heat_pos_iff, sub_pos]
  rw [← Fin.strictMono_iff_lt_succ (f := fun j => (q j).1)]
  change StrictMono ((fun v : ℝ × ℝ => v.1) ∘ Fin.cons (s, y) (Fin.snoc p (t, x))) ↔ _
  rw [Fin.comp_cons, Fin.comp_snoc, Fin.strictMono_cons, strictMono_snoc_iff]
  simp only [Fin.forall_iff_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hst, hs⟩, hm, ht⟩
    exact ⟨hst, hm, fun i => ⟨hs i, ht i⟩⟩
  · rintro ⟨hst, hm, hi⟩
    exact ⟨⟨hst, fun i => (hi i).1⟩, hm, fun i => (hi i).2⟩

end GreensCDRP

end
