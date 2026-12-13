module

public import PathLaws.Polymer.OCY.TodaRowLiftContinuity

@[expose] public section

/-! # Compact localization for the Toda row lift

O'Connell, Section 8: the triangular SDE and the local correction estimate.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8: the local correction estimate is uniform over a
compact set of initial states, extending `toda_row_lift_local_correction_bound`. -/
theorem toda_row_lift_compact_local_correction_bound (n : ℕ)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let A := C(Iic (1 : ℝ≥0), TodaState n)
    let B := C(Iic (1 : ℝ≥0), ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (z : TodaState (n + 1) × TodaState n) (a : A) =>
      (⟨fun u => WithLp.toLp 2 (z.2 + a u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_const.add a.continuous)⟩ :
        C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    let D := fun (a : A) (w : B) (u : Iic (1 : ℝ≥0)) =>
      (Fin.snoc (fun i => a u i - a ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1))
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ S, ∀ (a : A) (w : B) (u : Iic (1 : ℝ≥0)),
        ‖a‖ ≤ δ → ‖w‖ ≤ δ → (u.1 : ℝ) ≤ δ →
        ‖F 1 z.1 (p z a) w u - (z.1 + D a w u)‖ ≤ K * (u.1 : ℝ) := by
  classical
  intro A B F p D
  by_cases hempty : S = ∅
  · subst S
    exact ⟨1, zero_lt_one, 0, le_rfl, by intro z hz; exact (notMem_empty z hz).elim⟩
  let E := (TodaState (n + 1) × TodaState n) × ((A × B) × Iic (1 : ℝ≥0))
  let o : (A × B) × Iic (1 : ℝ≥0) := ((0, 0), ⟨0, zero_le_one⟩)
  let b := fun (q : E) (i : Fin (n + 1)) =>
    Real.exp (F 1 q.1.1 (p q.1 q.2.1.1) q.2.1.2 q.2.2 i.succ -
      (q.1.2 i + q.2.1.1 q.2.2 i))
  let d := fun q : E =>
    (Fin.snoc (b q) 0 : TodaState (n + 1)) - Fin.cons 0 (b q)
  -- The drift is jointly continuous in the initial state, inputs and time.
  have hp : Continuous (fun q : (TodaState (n + 1) × TodaState n) × A => p q.1 q.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
      (continuous_fst.fst.snd.add (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
  have hX : Continuous (fun q : E => F 1 q.1.1 (p q.1 q.2.1.1) q.2.1.2 q.2.2) :=
    continuous_eval.comp ((((Classical.choose_spec (exists_toda_row_lift_path n)).1 1).comp
      (continuous_fst.fst.prodMk ((hp.comp (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
        continuous_snd.fst.snd))).prodMk continuous_snd.snd)
  have hb (i : Fin (n + 1)) : Continuous (fun q : E => b q i) :=
    (((continuous_apply i.succ).comp hX).sub
      (((continuous_apply i).comp continuous_fst.snd).add
        ((continuous_apply i).comp (continuous_eval.comp
          (continuous_snd.fst.fst.prodMk continuous_snd.snd))))).rexp
  have hd : Continuous d := by
    apply continuous_pi
    intro j
    have hs : Continuous (fun q : E => (Fin.snoc (b q) 0 : TodaState (n + 1)) j) := by
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    have hc : Continuous (fun q : E => (Fin.cons 0 (b q) : TodaState (n + 1)) j) := by
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
    exact hs.sub hc
  -- Compactness bounds the initial drift and the tube lemma gives one input radius.
  obtain ⟨C, hC⟩ := (hS.image (hd.comp (continuous_id.prodMk continuous_const))).isBounded.exists_norm_le
  let K := max C 0 + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let U : Set E := {q | ‖d q‖ < K}
  have hU : IsOpen U := isOpen_lt hd.norm continuous_const
  have hbase (z : TodaState (n + 1) × TodaState n) (hz : z ∈ S) : (z, o) ∈ U := by
    dsimp only [U]
    have := hC (d (z, o)) (mem_image_of_mem _ hz)
    change ‖d (z, o)‖ < max C 0 + 1
    exact lt_of_le_of_lt this (lt_of_le_of_lt (le_max_left C 0) (lt_add_of_pos_right (max C 0) zero_lt_one))
  have htube : U ∈ (𝓝ˢ S) ×ˢ 𝓝 o :=
    hS.mem_nhdsSet_prod_of_forall (fun z hz => by
      rw [← nhds_prod_eq]
      exact hU.mem_nhds (hbase z hz))
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r / 2, half_pos hr, K, hK, ?_⟩
  intro z hz a w u ha hw hu
  have hsmall (v : Iic u.1) : ‖d (z, ((a, w), ⟨v.1, v.2.trans u.2⟩))‖ ≤ K := by
    have hv : (v.1 : ℝ) ≤ r / 2 := (show (v.1 : ℝ) ≤ u.1 from v.2).trans hu
    have hdist : dist (((a, w), ⟨v.1, v.2.trans u.2⟩) : (A × B) × Iic (1 : ℝ≥0)) o < r := by
      rw [Prod.dist_eq, Prod.dist_eq]
      change max (max ‖a‖ ‖w‖) |(v.1 : ℝ) - 0| < r
      rw [sub_zero, abs_of_nonneg v.1.coe_nonneg]
      exact (max_le (max_le ha hw) hv).trans_lt (half_lt_self hr)
    have hzV : z ∈ V := subset_of_mem_nhdsSet hV hz
    have hvW : ((a, w), ⟨v.1, v.2.trans u.2⟩) ∈ W := hball hdist
    have hmem : (z, ((a, w), ⟨v.1, v.2.trans u.2⟩)) ∈ U := hVW ⟨hzV, hvW⟩
    exact hmem.le
  have hD : (Fin.snoc (fun i => p z a u i - p z a ⟨0, zero_le_one⟩ i)
      (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1)) = D a w u := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [D, Fin.snoc_last]
    | cast i =>
      simp only [D, Fin.snoc_castSucc]
      change (z.2 i + a u i) - (z.2 i + a ⟨0, zero_le_one⟩ i) =
        a u i - a ⟨0, zero_le_one⟩ i
      ring
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK u.1.coe_nonneg)).2
  intro j
  -- Integrate the uniformly bounded coordinate drift.
  have hi := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.1 1 z.1 (p z a) w u j
  change Integrable (fun v : Iic u.1 => d (z, ((a, w), ⟨v.1, v.2.trans u.2⟩)) j)
      (occupationTimeMeasure u.1) ∧
    F 1 z.1 (p z a) w u j = z.1 j +
      (Fin.snoc (fun i => p z a u i - p z a ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1)) j +
      ∫ v : Iic u.1, d (z, ((a, w), ⟨v.1, v.2.trans u.2⟩)) j ∂occupationTimeMeasure u.1 at hi
  rw [hD] at hi
  have he : (F 1 z.1 (p z a) w u - (z.1 + D a w u)) j =
      ∫ v : Iic u.1, d (z, ((a, w), ⟨v.1, v.2.trans u.2⟩)) j ∂occupationTimeMeasure u.1 := by
    change F 1 z.1 (p z a) w u j - (z.1 j + D a w u j) = _
    rw [hi.2, add_sub_cancel_left]
  rw [he]
  have hbnd := norm_integral_le_of_norm_le_const (μ := occupationTimeMeasure u.1)
    (f := fun v : Iic u.1 => d (z, ((a, w), ⟨v.1, v.2.trans u.2⟩)) j)
    (ae_of_all _ fun v => (norm_le_pi_norm _ j).trans (hsmall v))
  rwa [FeynmanKacRegularityAux.occupationTimeMeasure_real_univ] at hbnd

end PathLaws.Polymer.OCY
