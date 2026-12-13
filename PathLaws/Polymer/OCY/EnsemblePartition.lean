module

public import PathLaws.Polymer.OCY.EnsembleWords

@[expose] public section

/-! # Partition integrals for the geometric RSK transform

Source: O'Connell 0910.0069, `sym` and the last-coordinate formula preceding
`dp`. The partition is the existing sealed semi-discrete simplex integral.
-/

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The last jump in the simplex formula preceding O'Connell `dp` splits
off the increment of the final row. -/
theorem simplexWeight_snoc (B : Environment) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y s : ℝ) (u : Fin d → ℝ) :
    simplexWeight B β m (d + 1) x y (Fin.snoc u s) =
      simplexWeight B β m d x s u *
        Real.exp (β.1 * (B (m + (d + 1 : ℕ)) y - B (m + (d + 1 : ℕ)) s)) := by
  simp only [simplexWeight, Fin.cons_snoc_eq_snoc_cons, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    mul_add, Real.exp_add]

/-- Fixing the last jump in the simplex preceding O'Connell `dp` leaves
a smaller ordered simplex whose right endpoint is that jump. -/
theorem snoc_mem_simplex_iff (d : ℕ) (x y s : ℝ) (u : Fin d → ℝ) :
    Fin.snoc u s ∈ simplex (d + 1) x y ↔ s ∈ Icc x y ∧ u ∈ simplex d x s := by
  constructor
  · rintro ⟨⟨hl, hr⟩, hm⟩
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simpa only [Fin.snoc_last] using hl (Fin.last d)
    · simpa only [Fin.snoc_last] using hr (Fin.last d)
    · intro i
      simpa only [Fin.snoc_castSucc] using hl i.castSucc
    · intro i
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        hm (show i.castSucc ≤ Fin.last d from Fin.le_last _)
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using hm (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rintro ⟨hs, ⟨hl, hr⟩, hm⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs.1
      | cast i => simpa only [Fin.snoc_castSucc] using hl i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs.2
      | cast i => simpa only [Fin.snoc_castSucc] using (hr i).trans hs.2
    · intro i j hij
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => exact le_rfl
        | cast i => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hr i
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact False.elim (by have := j.2; change d ≤ j.1 at hij; omega)
        | cast i =>
          simpa only [Fin.snoc_castSucc] using hm (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Last-coordinate Fubini decomposition of the simplex preceding O'Connell
`dp`, including integrability of the full integral and its sections. -/
theorem integral_simplex_last (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y : ℝ) :
    IntegrableOn (simplexWeight B β m (d + 1) x y) (simplex (d + 1) x y) volume ∧
    IntegrableOn (fun s => (∫ u in simplex d x s, simplexWeight B β m d x s u) *
      Real.exp (β.1 * (B (m + (d + 1 : ℕ)) y - B (m + (d + 1 : ℕ)) s)))
      (Icc x y) volume ∧
    (∀ s, IntegrableOn (simplexWeight B β m d x s) (simplex d x s) volume) ∧
    (∫ v in simplex (d + 1) x y, simplexWeight B β m (d + 1) x y v) =
      ∫ s in Icc x y, (∫ u in simplex d x s, simplexWeight B β m d x s u) *
        Real.exp (β.1 * (B (m + (d + 1 : ℕ)) y - B (m + (d + 1 : ℕ)) s)) := by
  classical
  -- Split Lebesgue measure into the last jump and the earlier jump times.
  let F := (simplex (d + 1) x y).indicator (simplexWeight B β m (d + 1) x y)
  have hF : Integrable F volume :=
    (integrableOn_simplexWeight B β m (d + 1) x y).integrable_indicator
      (isCompact_simplex (d + 1) x y).measurableSet
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm
  have he (p : ℝ × (Fin d → ℝ)) : e p = Fin.snoc p.2 p.1 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_last', Equiv.coe_fn_mk]
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ))
      (Fin.last d)).symm
  have hp : Integrable (fun p : ℝ × (Fin d → ℝ) => F (Fin.snoc p.2 p.1))
      (volume.prod volume) := by
    simpa only [Function.comp_def, he] using
      (hmp.integrable_comp_emb e.measurableEmbedding).2 hF
  -- Ordered sections are exactly the smaller simplices, including boundaries.
  have hsection (s : ℝ) : (∫ u, F (Fin.snoc u s)) =
      (Icc x y).indicator (fun s =>
        (∫ u in simplex d x s, simplexWeight B β m d x s u) *
          Real.exp (β.1 * (B (m + (d + 1 : ℕ)) y - B (m + (d + 1 : ℕ)) s))) s := by
    by_cases hs : s ∈ Icc x y
    · have heq : (fun u => F (Fin.snoc u s)) = (simplex d x s).indicator
          (fun u => simplexWeight B β m d x s u *
            Real.exp (β.1 * (B (m + (d + 1 : ℕ)) y - B (m + (d + 1 : ℕ)) s))) := by
        funext u
        by_cases hu : u ∈ simplex d x s
        · simp only [F, Set.indicator_of_mem ((snoc_mem_simplex_iff d x y s u).2 ⟨hs, hu⟩),
            Set.indicator_of_mem hu, simplexWeight_snoc]
        · simp only [F, Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (fun h => hu ((snoc_mem_simplex_iff d x y s u).1 h).2)]
      rw [heq, integral_indicator (isCompact_simplex d x s).measurableSet,
        integral_mul_const, Set.indicator_of_mem hs]
    · have heq : (fun u => F (Fin.snoc u s)) = 0 := by
        funext u
        exact Set.indicator_of_notMem (fun h => hs ((snoc_mem_simplex_iff d x y s u).1 h).1) _
      rw [heq, Set.indicator_of_notMem hs]
      exact integral_zero _ _
  have hi := hp.integral_prod_left
  simp_rw [hsection] at hi
  refine ⟨integrableOn_simplexWeight B β m (d + 1) x y,
    (integrable_indicator_iff measurableSet_Icc).1 hi,
    fun s => integrableOn_simplexWeight B β m d x s, ?_⟩
  calc
    _ = ∫ v, F v := (integral_indicator (isCompact_simplex (d + 1) x y).measurableSet).symm
    _ = ∫ p : ℝ × (Fin d → ℝ), F (Fin.snoc p.2 p.1) ∂volume.prod volume := by
      simpa only [he] using (hmp.integral_comp' F).symm
    _ = ∫ s, ∫ u, F (Fin.snoc u s) := integral_prod _ hp
    _ = _ := by simp_rw [hsection]; exact integral_indicator measurableSet_Icc

end PathLaws.Polymer.SemiDiscrete

namespace PathLaws.Polymer.OCY

/-- The labels after a completed row of sweeps preceding O'Connell `sym`. -/
def rowLabels (N k : ℕ) (hk : k ≤ N) (j : Fin (N + 1)) : Fin (N + 1) :=
  if h : j.1 ≤ k then ⟨k - j.1, by omega⟩ else j

/-- The labels during a descending sweep preceding O'Connell `sym`. -/
def sweepLabels (N k r : ℕ) (hk : k < N) (hr : r ≤ k + 1)
    (j : Fin (N + 1)) : Fin (N + 1) :=
  ⟨if j.1 < r then k - j.1 else if j.1 = r then k + 1
    else if j.1 ≤ k + 1 then k + 1 - j.1 else j.1, by split_ifs <;> omega⟩

/-- Completed-row labels give the established entrance exponents preceding
O'Connell `sym`. -/
theorem entranceSlopes_rowLabels (N k : ℕ) (hk : k ≤ N) :
    entranceSlopes N (rowLabels N k hk) = rowSlopes N k := by
  funext j
  simp only [entranceSlopes, rowLabels, rowSlopes]
  split_ifs with h
  · change ((k - j.1 : ℕ) : ℤ) - (j.1 : ℤ) = (k : ℤ) - 2 * (j.1 : ℤ)
    omega
  · omega

/-- Sweep labels give the established entrance exponents preceding O'Connell `sym`. -/
theorem entranceSlopes_sweepLabels (N k r : ℕ) (hk : k < N) (hr : r ≤ k + 1) :
    entranceSlopes N (sweepLabels N k r hk hr) = sweepSlopes N k r := by
  funext j
  simp only [entranceSlopes, sweepLabels, sweepSlopes, Fin.val_mk]
  split_ifs <;> omega

/-- The start of a sweep has the preceding completed-row labels in the
reduced-word argument preceding O'Connell `sym`. -/
theorem sweepLabels_start (N k : ℕ) (hk : k < N) :
    sweepLabels N k (k + 1) hk le_rfl = rowLabels N k hk.le := by
  apply entranceSlopes_injective N
  rw [entranceSlopes_sweepLabels, entranceSlopes_rowLabels, sweepSlopes_start]

/-- The end of a sweep has the next completed-row labels in the reduced-word
argument preceding O'Connell `sym`. -/
theorem sweepLabels_end (N k : ℕ) (hk : k < N) :
    sweepLabels N k 0 hk (by omega) = rowLabels N (k + 1) (by omega) := by
  apply entranceSlopes_injective N
  rw [entranceSlopes_sweepLabels, entranceSlopes_rowLabels, sweepSlopes_end]

/-- An elementary step advances the explicit sweep labels in the reduced-word
argument preceding O'Connell `sym`. -/
theorem swapLabels_sweep (N k r : ℕ) (hk : k < N) (hr : r + 1 ≤ k + 1) :
    swapLabels N (sweepLabels N k (r + 1) hk hr) ⟨r, by omega⟩ =
      sweepLabels N k r hk (by omega) := by
  apply entranceSlopes_injective N
  rw [entranceSlopes_swap, entranceSlopes_sweepLabels, entranceSlopes_sweepLabels,
    sweepSlopes_gap]
  exact sweepSlopes_update N k r (by omega) (by omega)

/-- Every descending sweep is admissible and reaches the next completed row
in the reduced-word argument preceding O'Connell `sym`. -/
theorem descendingWord_admissible (N k r : ℕ) (hk : k < N) (hr : r ≤ k + 1) :
    admissibleWord N (descendingWord N r (by omega)) (sweepLabels N k r hk hr) ∧
      wordLabels N (descendingWord N r (by omega)) (sweepLabels N k r hk hr) =
        rowLabels N (k + 1) (by omega) := by
  induction r with
  | zero => exact ⟨trivial, sweepLabels_end N k hk⟩
  | succ r ih =>
    have hi : sweepLabels N k (r + 1) hk hr (Fin.castSucc ⟨r, by omega⟩) <
        sweepLabels N k (r + 1) hk hr (Fin.succ ⟨r, by omega⟩) := by
      have H : entranceSlopes N (sweepLabels N k (r + 1) hk hr) (Fin.succ ⟨r, by omega⟩) -
          entranceSlopes N (sweepLabels N k (r + 1) hk hr) (Fin.castSucc ⟨r, by omega⟩) =
          (r : ℤ) := by
        rw [entranceSlopes_sweepLabels]
        exact sweepSlopes_gap N k r (by omega)
      simp only [entranceSlopes, Fin.val_succ, Fin.val_castSucc] at H
      change (sweepLabels N k (r + 1) hk hr (Fin.castSucc ⟨r, by omega⟩)).1 <
        (sweepLabels N k (r + 1) hk hr (Fin.succ ⟨r, by omega⟩)).1
      omega
    rw [descendingWord_succ]
    simp only [admissibleWord, wordLabels]
    rw [swapLabels_sweep]
    exact ⟨⟨hi, (ih (by omega)).1⟩, (ih (by omega)).2⟩

/-- Every prefix of the approved word is admissible with the explicit row
labels in the reduced-word argument preceding O'Connell `sym`. -/
theorem prefixWord_admissible (N k : ℕ) (hk : k ≤ N) :
    admissibleWord N (prefixWord N k hk) id ∧
      wordLabels N (prefixWord N k hk) id = rowLabels N k hk := by
  induction k with
  | zero =>
    refine ⟨trivial, ?_⟩
    funext j
    change j = rowLabels N 0 hk j
    simp only [rowLabels]
    split_ifs with h
    · apply Fin.ext
      dsimp only
      omega
    · rfl
  | succ k ih =>
    obtain ⟨ha, hd⟩ := ih (by omega)
    have hs := descendingWord_admissible N k (k + 1) (by omega) le_rfl
    rw [sweepLabels_start] at hs
    rw [prefixWord_succ, admissibleWord_append, wordLabels_append, hd]
    exact ⟨⟨ha, hs.1⟩, hs.2⟩

/-- The full approved word reverses the labels, hence reaches a terminal
state in the reduced-word argument preceding O'Connell `sym`. -/
theorem transformWord_admissible (N : ℕ) :
    admissibleWord N (transformWord N) id ∧ wordLabels N (transformWord N) id = Fin.rev := by
  obtain ⟨ha, hd⟩ := prefixWord_admissible N N le_rfl
  rw [prefixWord_full] at ha hd
  refine ⟨ha, hd.trans ?_⟩
  funext j
  apply Fin.ext
  simp only [rowLabels, dite_eq_left (show j.1 ≤ N by omega), Fin.val_mk, Fin.val_rev]
  omega

/-- The approved longest word and its reflection give the same output in
O'Connell `sym`. Admissibility, all entrance guards, and termination are proved
for both words before applying the local braid diamonds. -/
theorem transformWord_reflected_unique (N : ℕ) (w : InputPaths N)
    (η ξ : EnsemblePaths N)
    (hη : transform_steps N (transformWord N) (positiveRestriction N w) η)
    (hξ : transform_steps N ((transformWord N).map Fin.rev) (positiveRestriction N w) ξ) :
    η = ξ := by
  -- Start with the identity labels and the original continuous input.
  have hzero : entranceSlopes N id = rowSlopes N 0 := by
    funext j
    simp only [entranceSlopes, id_eq, rowSlopes]
    split_ifs <;> omega
  let x : EntranceState N := ⟨id, positiveRestriction N w, ⟨w, by
    rw [hzero, logLift_initial]⟩⟩
  obtain ⟨y, hdy, hy, hxy⟩ := x.word (transformWord N) (transformWord_admissible N).1
  -- Reflection preserves admissibility and the terminal reversed labels.
  have hri : reverseLabels N id = id := by
    funext k
    exact Fin.rev_rev k
  have hrr : reverseLabels N Fin.rev = Fin.rev := by
    funext k
    simp only [reverseLabels, Fin.rev_rev]
  obtain ⟨ha, hd⟩ := admissibleWord_reflect N (transformWord N) id
    (transformWord_admissible N).1
  rw [hri] at ha hd
  rw [(transformWord_admissible N).2, hrr] at hd
  obtain ⟨z, hdz, hz, hxz⟩ := x.word ((transformWord N).map Fin.rev) ha
  have hterminal (u : EntranceState N) (hu : u.labels = Fin.rev) :
      ∀ v, ¬EntranceStep u v := by
    rintro v ⟨i, hi, _, _⟩
    rw [hu, Fin.rev_lt_rev] at hi
    have H : i.1 + 1 < i.1 := hi
    omega
  have heq : y = z := entranceStep_terminal_unique x y z hxy hxz
    (hterminal y (hdy.trans (transformWord_admissible N).2)) (hterminal z (hdz.trans hd))
  -- Single-valuedness identifies the supplied outputs with these terminal paths.
  exact (transform_steps_unique N _ _ _ _ hη hy).trans
    ((congrArg EntranceState.paths heq).trans (transform_steps_unique N _ _ _ _ hξ hz).symm)

/-- Negation and reversal of continuous inputs in O'Connell `sym`. -/
def reverseNegateInput (N : ℕ) (w : InputPaths N) : InputPaths N := fun j => -w j.rev

/-- Restriction to positive time respects the input involution in O'Connell `sym`. -/
theorem positiveRestriction_reverseNegateInput (N : ℕ) (w : InputPaths N) :
    positiveRestriction N (reverseNegateInput N w) = reverseNegate N (positiveRestriction N w) :=
  rfl

/-- O'Connell `sym`: the complete geometric transform commutes with negation
and reversal of the input curves. -/
theorem ocy_transform_sym (N : ℕ) (T : OCYTransform N) (w : InputPaths N) :
    T.1 (reverseNegateInput N w) = reverseNegate N (T.1 w) := by
  apply transformWord_reflected_unique N (reverseNegateInput N w) _ _ (T.2 _)
  simpa only [positiveRestriction_reverseNegateInput] using
    transform_steps_reverseNegate N (transformWord N) _ _ (T.2 w)

/-- The successor recursion for the sealed partition in O'Connell `dp`.
The jump onto the new last row is integrated over positive times up to `t`. -/
theorem ocy_partition_successor (k : ℕ)
    (B : PathLaws.Polymer.SemiDiscrete.Environment) (t : PositiveTime) :
    IntegrableOn (fun s : PositiveTime =>
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (k : ℤ)), by positivity⟩ ⟨(0, s.1), s.2.le⟩).1 *
      Real.exp (B (k + 1 : ℕ) t.1 - B (k + 1 : ℕ) s.1))
      (Iic t) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
      ⟨(0, (k + 1 : ℕ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 =
      ∫ s in Iic t,
        (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
          ⟨(0, (k : ℤ)), by positivity⟩ ⟨(0, s.1), s.2.le⟩).1 *
        Real.exp (B (k + 1 : ℕ) t.1 - B (k + 1 : ℕ) s.1)
        ∂(volume.comap (Subtype.val : PositiveTime → ℝ)) := by
  -- Disintegrate the sealed simplex at its last jump.
  have hlast := PathLaws.Polymer.SemiDiscrete.integral_simplex_last
    B ⟨1, by norm_num⟩ 0 k 0 t.1
  simp only [one_mul, zero_add] at hlast
  let F : ℝ → ℝ := fun s =>
    (∫ u in PathLaws.Polymer.SemiDiscrete.simplex k 0 s,
      PathLaws.Polymer.SemiDiscrete.simplexWeight B ⟨1, by norm_num⟩ 0 k 0 s u) *
      Real.exp (B (k + 1 : ℕ) t.1 - B (k + 1 : ℕ) s)
  have hFi : IntegrableOn F (Ioc 0 t.1) volume :=
    hlast.2.1.mono_set Ioc_subset_Icc_self
  obtain ⟨hi, hval⟩ := positiveTime_integral_Ioc F t hFi
  -- Endpoints have zero Lebesgue mass; no value at entrance time is needed.
  have hdim : ((k : ℤ) - 0).toNat = k := by omega
  have hdim' : (((k + 1 : ℕ) : ℤ) - 0).toNat = k + 1 := by omega
  have heq : (fun s : PositiveTime => F s.1) = fun s : PositiveTime =>
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (k : ℤ)), by positivity⟩ ⟨(0, s.1), s.2.le⟩).1 *
        Real.exp (B (k + 1 : ℕ) t.1 - B (k + 1 : ℕ) s.1) := by
    dsimp only [PathLaws.Polymer.SemiDiscrete.zSd]
    rw [hdim]
  rw [heq] at hi hval
  refine ⟨hi, ?_⟩
  change (∫ v in PathLaws.Polymer.SemiDiscrete.simplex _ 0 t.1,
    PathLaws.Polymer.SemiDiscrete.simplexWeight B _ 0 _ 0 t.1 v) = _
  rw [hdim', hlast.2.2.2, integral_Icc_eq_integral_Ioc]
  exact hval.symm

/-- The negative input rows used for the last-coordinate formula preceding
O'Connell `dp`. -/
def negatedRows (N : ℕ) (B : PathLaws.Polymer.SemiDiscrete.Environment) : InputPaths N :=
  fun i => ⟨fun t => -B (i.1 : ℤ) t, by fun_prop⟩

/-- After any number of sweeps, the last processed curve is minus the log
partition over the processed rows, as in the formula preceding O'Connell `dp`.
The zero-start normalization removes the initial increment of the first row. -/
theorem transform_prefix_last_eq_neg_log_zSd (N k : ℕ) (hk : k ≤ N)
    (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (hB : ∀ i : Fin (N + 1), B (i.1 : ℤ) 0 = 0)
    (η : EnsemblePaths N)
    (hη : transform_steps N (prefixWord N k hk)
      (positiveRestriction N (negatedRows N B)) η) (t : PositiveTime) :
    η ⟨k, by omega⟩ t = -Real.log
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (k : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 := by
  induction k generalizing η t with
  | zero =>
    -- The zero-dimensional simplex is the exponential of the first increment.
    have heq : η = positiveRestriction N (negatedRows N B) := hη
    have hzero : B 0 0 = 0 := hB 0
    have hz := PathLaws.Polymer.SemiDiscrete.zSd_same_level_provider
      B ⟨1, by norm_num⟩ 0 ⟨(0, t.1), t.2.le⟩
    have hz' : (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, 0), le_rfl⟩ ⟨(0, t.1), t.2.le⟩).1 = Real.exp (B 0 t.1) := by
      simpa only [one_mul, hzero, sub_zero] using hz
    calc
      η ⟨0, by omega⟩ t = -B 0 t.1 := by rw [heq]; rfl
      _ = -Real.log (Real.exp (B 0 t.1)) := by rw [Real.log_exp]
      _ = _ := congrArg (fun z : ℝ => -Real.log z) hz'.symm
  | succ k ih =>
    -- The next sweep changes its last coordinate only at its first step.
    obtain ⟨ζ, hζ, hstep⟩ := transform_prefix_successor_last N k hk
      (negatedRows N B) η hη
    have hprevious (s : PositiveTime) := ih (by omega) ζ hζ s
    have hpositive (s : PositiveTime) := ocy_partition_pos k B s
    -- Rewrite the elementary integrand with the preceding partition.
    have he (s : PositiveTime) : Real.exp
        (positiveRestriction N (negatedRows N B) ⟨k + 1, by omega⟩ s -
          ζ ⟨k, by omega⟩ s) =
        (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
          ⟨(0, (k : ℤ)), by positivity⟩ ⟨(0, s.1), s.2.le⟩).1 *
          Real.exp (-B (k + 1 : ℕ) s.1) := by
      rw [hprevious s]
      change Real.exp (-B (k + 1 : ℕ) s.1 - -Real.log _) = _
      rw [sub_neg_eq_add, Real.exp_add, Real.exp_log (hpositive s), mul_comm]
    -- The sealed simplex recursion supplies the same integral with the final
    -- increment of the new row factored out.
    have hrec : (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (k + 1 : ℕ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 =
        Real.exp (B (k + 1 : ℕ) t.1) *
          (∫ s in Iic t, Real.exp
            (positiveRestriction N (negatedRows N B) ⟨k + 1, by omega⟩ s -
              ζ ⟨k, by omega⟩ s)
            ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) := by
      rw [(ocy_partition_successor k B t).2, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with s
      rw [he, Real.exp_sub, Real.exp_neg]
      ring
    -- Strict positivity of the elementary integral permits the logarithm.
    rw [(hstep t).2.2]
    rw [hrec, Real.log_mul (Real.exp_ne_zero _) (hstep t).2.1.ne', Real.log_exp]
    change -B (k + 1 : ℕ) t.1 - _ = -(B (k + 1 : ℕ) t.1 + _)
    ring

/-- The last-coordinate formula preceding O'Connell `dp` for the complete
geometric transform and negative input rows. -/
theorem ocy_last_curve_eq_neg_log_zSd (N : ℕ) (T : OCYTransform N)
    (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (hB : ∀ i : Fin (N + 1), B (i.1 : ℤ) 0 = 0) (t : PositiveTime) :
    0 < (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
      ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 ∧
    T.1 (negatedRows N B) (Fin.last N) t = -Real.log
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 := by
  refine ⟨ocy_partition_pos N B t, ?_⟩
  exact transform_prefix_last_eq_neg_log_zSd N N le_rfl B hB _ (T.2 _) t

/-- Negating and reversing the reversed rows gives the negative forward rows
in the passage from O'Connell `sym` to `dp`. -/
theorem reverseNegateInput_reversedRows (N : ℕ)
    (B : PathLaws.Polymer.SemiDiscrete.Environment) :
    reverseNegateInput N (reversedRows N B) = negatedRows N B := by
  funext j
  apply ContinuousMap.ext
  intro t
  change -B ((N : ℤ) - (j.rev.1 : ℤ)) t = -B (j.1 : ℤ) t
  have hlevel : (N : ℤ) - (j.rev.1 : ℤ) = (j.1 : ℤ) := by
    simp only [Fin.val_rev]
    omega
  rw [hlevel]

/-- O'Connell `sym` and `dp`: with reversed zero-start rows, the first curve is
the logarithm of the existing one-polymer partition function at temperature one.
The partition function retains its integral certificate, and its positivity is
asserted before taking the logarithm. -/
theorem ocy_first_curve_eq_log_zSd_provider (N : ℕ) (T : OCYTransform N)
    (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (hB : ∀ i : Fin (N + 1), B (i.1 : ℤ) 0 = 0) (t : PositiveTime) :
    0 < (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
      ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 ∧
    T.1 (reversedRows N B) 0 t = Real.log
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 := by
  refine ⟨ocy_partition_pos N B t, ?_⟩
  -- Reflect the last-coordinate identity using the established longest-word symmetry.
  have hs := congrArg (fun η : EnsemblePaths N => η (Fin.last N) t)
    (ocy_transform_sym N T (reversedRows N B))
  rw [reverseNegateInput_reversedRows, (ocy_last_curve_eq_neg_log_zSd N T B hB t).2] at hs
  simpa only [reverseNegate, Fin.rev_last, ContinuousMap.neg_apply] using (neg_inj.mp hs).symm

end PathLaws.Polymer.OCY

end
