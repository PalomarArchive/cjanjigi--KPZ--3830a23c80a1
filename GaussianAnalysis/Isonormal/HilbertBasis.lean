module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Bases
import Mathlib.Basic.Countable.Small
import Mathlib.Tactic

/-!
# Run 080 intake: ga_HB

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Isonormal.HilbertBasis`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-W); calibration written in the audit
-/

public section
namespace GaussianAnalysis
open Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem exists_countable_hilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℝ H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have horth : Orthonormal ℝ ((↑) : w → H) := by
    rw [← hb]
    exact b.orthonormal
  have hcount : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : w => Metric.ball (i : H) (1 / 2)) ?_ (fun _ => Metric.isOpen_ball)
      (fun i => ⟨i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have h2 : ‖(i : H) - j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, horth.norm_eq_one, horth.norm_eq_one, horth.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((i : H) - j)]
  have : Small.{0} w := Countable.toSmall.{0} w
  let e : w ≃ Shrink.{0} w := equivShrink.{0} w
  refine ⟨Shrink.{0} w, Countable.of_equiv _ e,
    ⟨HilbertBasis.mk (v := fun j => ((e.symm j : w) : H)) (horth.comp _ e.symm.injective) ?_⟩⟩
  have hr : Set.range (fun j => ((e.symm j : w) : H)) = Set.range ((↑) : w → H) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp⟩
  rw [hr, ← hb, b.dense_span]

end GaussianAnalysis
end
