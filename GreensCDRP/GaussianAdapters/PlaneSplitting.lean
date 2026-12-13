module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic

/-!
# Run 080 intake: adp_AS_split

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.GaussianAdapters.PlaneSplitting`.

Origin: Run 077 (drafting), audited in Run 080 (group ADP-U)
-/

public section
namespace GreensCDRP.GaussianAdapters

open MeasureTheory
open scoped ENNReal

theorem sigmaFinite_volume_plane :
    SigmaFinite (volume : Measure (ℝ × ℝ)) := by
  infer_instance

theorem volume_plane_splits (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hpos : 0 < volume s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < volume t ∧ volume t < volume s := by
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
    change NullSingletonClass ((volume : Measure ℝ).prod volume)
    infer_instance
  let ν : Measure (ℝ × ℝ) := volume.restrict s
  have : NullSingletonClass ν := by dsimp [ν]; infer_instance
  have : NeZero ν := ⟨fun hz => hpos.ne' (Measure.restrict_eq_zero.mp hz)⟩
  have hne : ∀ b : ℝ × ℝ, ∃ᵐ x ∂ν, (id x : ℝ × ℝ) ≠ b :=
    fun b => (Measure.ae_ne ν b).frequently
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_forall_mem_nhds_pos_measure_preimage hne
  let r := dist a b / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hab) (by norm_num)
  have hapos : 0 < ν (Metric.ball a r) := ha _ (Metric.ball_mem_nhds a hr)
  have hbpos : 0 < ν (Metric.ball b r) := hb _ (Metric.ball_mem_nhds b hr)
  have hdisj : Disjoint (Metric.ball a r) (Metric.ball b r) :=
    Metric.ball_disjoint_ball (by dsimp [r]; linarith [dist_nonneg (x := a) (y := b)])
  have hfin : ν (Metric.ball a r) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_ball_lt_top).ne
  have hlt : ν (Metric.ball a r) < ν Set.univ := by
    apply lt_of_lt_of_le (ENNReal.lt_add_right hfin hbpos.ne')
    rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
    exact measure_mono (Set.subset_univ _)
  refine ⟨s ∩ Metric.ball a r, Set.inter_subset_left, hs.inter Metric.isOpen_ball.measurableSet,
    ?_, ?_⟩
  · simpa only [ν, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_comm] using hapos
  · simpa only [ν, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_univ,
      Set.inter_comm] using hlt

end GreensCDRP.GaussianAdapters
end
