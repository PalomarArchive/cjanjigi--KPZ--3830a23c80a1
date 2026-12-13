module

public import PathLaws.Cadlag.PathsAux
public import PathLaws.Frozen.KH.MeasurableJumpSet.MonotoneCadlagPath
public import PathLaws.Frozen.KH.MeasurableJumpSet.JumpSet
public import PathLaws.Frozen.KH.MeasurableJumpSet.RationalJumpCrossing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Rational codes for monotone càdlàg jumps

The measurable-law step of H `thm:jumps_every_edge`, with repair KH-E5.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PathLaws.Monotone.MeasurableJumps

/-- A jump has a rational level strictly between its left limit and value;
this is the jump detection step in H `thm:jumps_every_edge` (KH-E5). -/
theorem mem_jumpSet_iff (F : MonotoneCadlagPath) (t : ℝ) :
    t ∈ jumpSet F.1 ↔ ∃ q : ℚ, rational_jump_crossing F.1 q t := by
  -- Right continuity identifies continuity with equality to the left limit.
  have hright : Function.rightLim F.1.1 t = F.1.1 t :=
    F.2.continuousWithinAt_Ioi_iff_rightLim_eq.mp (F.1.2.isRightContinuous t)
  have hcont : ContinuousAt F.1.1 t ↔ Function.leftLim F.1.1 t = F.1.1 t := by
    rw [F.2.continuousAt_iff_leftLim_eq_rightLim, hright]
  change (¬ ContinuousAt F.1.1 t) ↔ _
  rw [hcont]
  constructor
  · intro hne
    have hgap := lt_of_le_of_ne (F.2.leftLim_le le_rfl) hne
    obtain ⟨q, hleft, hvalue⟩ := exists_rat_btwn hgap
    exact ⟨q, hleft, hvalue⟩
  · rintro ⟨q, hleft, hvalue⟩ heq
    exact (ne_of_lt (hleft.trans hvalue)) heq

/-- A monotone path crosses a rational level strictly at at most one jump,
as used in H `thm:jumps_every_edge` (KH-E5). -/
theorem crossing_unique (F : MonotoneCadlagPath) (q : ℚ) (s t : ℝ)
    (hs : rational_jump_crossing F.1 q s)
    (ht : rational_jump_crossing F.1 q t) : s = t := by
  -- An earlier value is bounded by the later left limit.
  apply le_antisymm <;> apply le_of_not_gt
  · intro hts
    exact (not_lt_of_ge (F.2.le_leftLim hts)) (hs.1.trans ht.2)
  · intro hst
    exact (not_lt_of_ge (F.2.le_leftLim hst)) (ht.1.trans hs.2)

/-- The extended first time that rational-time evaluations exceed a level.
Infinite times retain their meaning, including when the level is never crossed. -/
noncomputable def crossingTime (F : MonotoneCadlagPath) (r : ℚ) : EReal :=
  ⨅ s : ℚ, if (r : ℝ) < F.1.1 (s : ℝ) then ((s : ℝ) : EReal) else ⊤

private theorem measurable_crossingTime (r : ℚ) : Measurable (fun F => crossingTime F r) := by
  classical
  apply Measurable.iInf
  intro s
  exact measurable_const.ite
    (measurableSet_lt measurable_const
      ((PathLaws.Cadlag.measurable_eval_provider (s : ℝ)).comp measurable_subtype_coe))
    measurable_const

private theorem crossingTime_lt_iff (F : MonotoneCadlagPath) (r : ℚ) (x : ℝ) :
    crossingTime F r < (x : EReal) ↔
      ∃ s : ℚ, (s : ℝ) < x ∧ (r : ℝ) < F.1.1 (s : ℝ) := by
  classical
  simp only [crossingTime, iInf_lt_iff]
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : (r : ℝ) < F.1.1 (s : ℝ)
    · rw [ite_eq_left h, EReal.coe_lt_coe_iff] at hs
      exact ⟨s, hs, h⟩
    · rw [ite_eq_right h] at hs
      exact False.elim (not_top_lt hs)
  · rintro ⟨s, hs, h⟩
    exact ⟨s, by rw [ite_eq_left h, EReal.coe_lt_coe_iff]; exact hs⟩

private theorem crossingTime_eq (F : MonotoneCadlagPath) (r : ℚ) (t : ℝ)
    (h : rational_jump_crossing F.1 r t) : crossingTime F r = (t : EReal) := by
  classical
  -- No evaluation strictly before the jump can exceed the crossed level.
  have hlower : (t : EReal) ≤ crossingTime F r := by
    apply le_iInf
    intro s
    split_ifs with hs
    · apply EReal.coe_le_coe
      exact le_of_not_gt fun hst => (not_lt_of_ge (F.2.le_leftLim hst)) (h.1.trans hs)
    · exact le_top
  -- Rational times immediately after the jump do exceed the level.
  apply le_antisymm ?_ hlower
  apply le_of_not_gt
  intro hgt
  obtain ⟨x, htx, hxt⟩ := EReal.exists_between_coe_real hgt
  obtain ⟨s, hts, hsx⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp htx)
  have hvalue := h.2.trans_le (F.2 hts.le)
  exact (not_lt_of_ge hxt.le) ((crossingTime_lt_iff F r x).mpr ⟨s, hsx, hvalue⟩)

private theorem leftLim_le_of_crossingTime_eq (F : MonotoneCadlagPath) (r : ℚ) (t : ℝ)
    (h : crossingTime F r = (t : EReal)) : Function.leftLim F.1.1 t ≤ (r : ℝ) := by
  -- Values before the first crossing lie below the level; pass to the left limit.
  apply le_of_tendsto (F.2.tendsto_leftLim t)
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply le_of_not_gt
  intro hrx
  obtain ⟨s, hxs, hst⟩ := exists_rat_btwn hx
  have hlt := (crossingTime_lt_iff F r t).mpr ⟨s, hst, hrx.trans_le (F.2 hxs.le)⟩
  rw [h] at hlt
  exact (lt_irrefl _) hlt

private theorem le_value_of_crossingTime_eq (F : MonotoneCadlagPath) (r : ℚ) (t : ℝ)
    (h : crossingTime F r = (t : EReal)) : (r : ℝ) ≤ F.1.1 t := by
  -- Every later neighborhood contains a crossing; use right continuity at the time.
  apply ge_of_tendsto (F.1.2.isRightContinuous t)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlt : crossingTime F r < (x : EReal) := by
    rw [h, EReal.coe_lt_coe_iff]
    exact hx
  obtain ⟨s, hsx, hrs⟩ := (crossingTime_lt_iff F r x).mp hlt
  exact (hrs.trans_le (F.2 hsx.le)).le

/-- Three finite first-crossing times coincide inside one jump precisely on
the measurable event used in the KH-E5 rational code. -/
def crossingEvent (F : MonotoneCadlagPath) (q : ℚ) : Prop :=
  crossingTime F q ≠ ⊤ ∧ crossingTime F q ≠ ⊥ ∧
    ∃ a b : ℚ, a < q ∧ q < b ∧
      crossingTime F a = crossingTime F q ∧ crossingTime F b = crossingTime F q

private theorem measurable_crossingEvent (q : ℚ) : Measurable (fun F => crossingEvent F q) := by
  have hm := measurable_crossingTime
  apply Measurable.and ((hm q).eq_const ⊤).not
  apply Measurable.and ((hm q).eq_const ⊥).not
  apply Measurable.exists
  intro a
  apply Measurable.exists
  intro b
  exact measurable_const.and (measurable_const.and
    (((hm a).eq (hm q)).and ((hm b).eq (hm q))))

private theorem crossingEvent_of_crossing (F : MonotoneCadlagPath) (q : ℚ) (t : ℝ)
    (h : rational_jump_crossing F.1 q t) : crossingEvent F q := by
  -- Choose two more rational levels strictly inside the same jump.
  obtain ⟨a, ha, haq⟩ := exists_rat_btwn h.1
  obtain ⟨b, hqb, hb⟩ := exists_rat_btwn h.2
  have htime := crossingTime_eq F q t h
  refine ⟨?_, ?_, a, b, ?_, ?_, ?_, ?_⟩
  · rw [htime]
    exact EReal.coe_ne_top t
  · rw [htime]
    exact EReal.coe_ne_bot t
  · exact_mod_cast haq
  · exact_mod_cast hqb
  · exact (crossingTime_eq F a t ⟨ha, haq.trans h.2⟩).trans htime.symm
  · exact (crossingTime_eq F b t ⟨h.1.trans hqb, hb⟩).trans htime.symm

private theorem crossing_of_crossingEvent (F : MonotoneCadlagPath) (q : ℚ)
    (h : crossingEvent F q) :
    rational_jump_crossing F.1 q (crossingTime F q).toReal := by
  -- The outer levels bound the left limit and value at their common finite time.
  obtain ⟨htop, hbot, a, b, haq, hqb, ha, hb⟩ := h
  have htime := EReal.coe_toReal htop hbot
  have hleft := leftLim_le_of_crossingTime_eq F a _ (ha.trans htime.symm)
  have hvalue := le_value_of_crossingTime_eq F b _ (hb.trans htime.symm)
  exact ⟨hleft.trans_lt (by exact_mod_cast haq),
    lt_of_lt_of_le (by exact_mod_cast hqb) hvalue⟩

/-- The KH-E5 code returns a real crossing time only on the finite strict-jump
event, and otherwise records that the rational level does not code a jump. -/
noncomputable def rationalJumpCode (F : MonotoneCadlagPath) (q : ℚ) : ℝ ⊕ Unit := by
  classical
  exact if crossingEvent F q then Sum.inl (crossingTime F q).toReal else Sum.inr ()

/-- The rational jump code is measurable for H's coordinate σ-field
in `thm:jumps_every_edge`, with repair KH-E5. -/
theorem measurable_rationalJumpCode : Measurable rationalJumpCode := by
  classical
  apply Measurable.of_eval
  intro q
  exact ((measurable_inl : Measurable (Sum.inl : ℝ → ℝ ⊕ Unit)).comp
    (measurable_ereal_toReal.comp (measurable_crossingTime q))).ite
    (measurable_crossingEvent q).setOf measurable_const

/-- Each real entry of the KH-E5 code is exactly the strict rational crossing
specified in H `thm:jumps_every_edge`. -/
theorem rationalJumpCode_eq_iff (F : MonotoneCadlagPath) (q : ℚ) (t : ℝ) :
    rationalJumpCode F q = Sum.inl t ↔ rational_jump_crossing F.1 q t := by
  classical
  constructor
  · intro h
    by_cases he : crossingEvent F q
    · have ht : (crossingTime F q).toReal = t := by
        simpa only [rationalJumpCode, ite_eq_left he, Sum.inl.injEq] using h
      exact ht ▸ crossing_of_crossingEvent F q he
    · simp only [rationalJumpCode, ite_eq_right he, Sum.inr_ne_inl] at h
  · intro h
    have he := crossingEvent_of_crossing F q t h
    simp only [rationalJumpCode, ite_eq_left he, crossingTime_eq F q t h, EReal.toReal_coe]

/-- The real image of the rational code is the whole jump set in
H `thm:jumps_every_edge` (KH-E5). -/
theorem mem_jumpSet_iff_code (F : MonotoneCadlagPath) (t : ℝ) :
    t ∈ jumpSet F.1 ↔ ∃ q : ℚ, rationalJumpCode F q = Sum.inl t := by
  simp only [mem_jumpSet_iff, rationalJumpCode_eq_iff]

end PathLaws.Monotone.MeasurableJumps

end
