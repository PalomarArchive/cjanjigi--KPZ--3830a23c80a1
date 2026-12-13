module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import GreensCDRP.Walsh.TwoSmooth

/-!
# W9: the moment inequality for martingale differences, in Minkowski form

Interface of helper item W9 (Run 035 plan, revision 2.1, §4.2). For `p ≥ 2`, an increasing family
of sub-σ-algebras `m_j` and martingale differences `d_j` (`d_j` is `m_{j+1}`-measurable, in `L^p`,
with `𝔼[d_j | m_j] = 0`),

`‖∑_{j < n} d_j‖_p² ≤ (p - 1) ∑_{j < n} ‖d_j‖_p²`.

This replaces "BDG, then Hölder" in the printed moment lemmas (Run 035 decision on Q3; plan §6,
PD1). The σ-algebras are a family `m : ℕ → MeasurableSpace Ω`, which is never captured as the
ambient instance.
-/

public section

namespace GreensCDRP

open MeasureTheory

/-- W9. `‖∑_{j < n} d_j‖_p² ≤ (p - 1) ∑_{j < n} ‖d_j‖_p²` for martingale differences. -/
theorem eLpNorm_sum_sq_le_of_condExp_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ → MeasurableSpace Ω) (hm : ∀ j, m j ≤ mΩ)
    (hmono : Monotone m) (p : ℝ) (hp : 2 ≤ p) (d : ℕ → Ω → ℝ)
    (hdm : ∀ j, StronglyMeasurable[m (j + 1)] (d j))
    (hdL : ∀ j, MemLp (d j) (ENNReal.ofReal p) P) (hd : ∀ j, P[d j | m j] =ᵐ[P] 0) (n : ℕ) :
    eLpNorm (fun ω => ∑ j ∈ Finset.range n, d j ω) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) * ∑ j ∈ Finset.range n, eLpNorm (d j) (ENNReal.ofReal p) P ^ 2 :=
  by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : StronglyMeasurable[m n] (fun ω => ∑ j ∈ Finset.range n, d j ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (hdm j).mono (hmono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
    have hSL : MemLp (fun ω => ∑ j ∈ Finset.range n, d j ω) (ENNReal.ofReal p) P :=
      memLp_finsetSum _ fun j _ => hdL j
    have key := GreensCDRP.eLpNorm_add_sq_le_of_condExp_eq_zero P (hm n) p hp _ (d n) hS hSL
      (hdL n) (hd n)
    have heq : (fun ω => ∑ j ∈ Finset.range (n + 1), d j ω) =
        (fun ω => ∑ j ∈ Finset.range n, d j ω) + d n := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [heq, Finset.sum_range_succ, mul_add]
    exact key.trans (add_le_add ih le_rfl)

end GreensCDRP

end
