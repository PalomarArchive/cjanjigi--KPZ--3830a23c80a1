module

public import PathLaws.Polymer.OCY.TodaEntranceTriangleConcentration
public import PathLaws.Polymer.OCY.TodaEntranceSweepLimit
public import PathLaws.Polymer.OCY.TodaFiniteStartTrianglePath
public import PathLaws.Convergence.ConcentratedIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- Forward construction of the finite-start rows from their initial rows and
scalar drivers, as in O'Connell, Section 8. -/
noncomputable def entranceForwardRows (T : ℝ≥0)
    (x : (k : ℕ) → Fin (k + 1) → ℝ) (w : ℕ → C(Iic T, ℝ)) :
    (k : ℕ) → C(Iic T, EuclideanSpace ℝ (Fin (k + 1)))
  | 0 => ⟨fun u => WithLp.toLp 2 (fun _ => x 0 0 + w 0 u),
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => continuous_const.add (w 0).continuous)⟩
  | k + 1 =>
    let q := rowLift (k + 1) T (x (k + 1)) (entranceForwardRows T x w k) (w (k + 1))
    ⟨fun u => WithLp.toLp 2 (q u),
      (PiLp.continuous_toLp 2 (fun _ : Fin (k + 2) => ℝ)).comp q.continuous⟩

/-- O'Connell, Section 8 recursion and Proposition 8.3: the forward row
construction is the recursive finite-start triangle path of
`finiteStartTrianglePath` when its rows and drivers are those of the triangle. -/
theorem entranceForwardRows_eq_finiteStartTrianglePath (N : ℕ) (T : ℝ≥0)
    (a : TodaState N) (b : TriangleCoordinates N) (d : InputPaths N)
    (x : (k : ℕ) → Fin (k + 1) → ℝ) (w : ℕ → C(Iic T, ℝ))
    (hx : ∀ k (hk : k ≤ N) (i : Fin (k + 1)), x k i =
      triangleEntry N a b ⟨k, Nat.lt_succ_of_le hk⟩ i)
    (hw : ∀ k (hk : k ≤ N), w k = scalarArc 0 T (d ⟨k, Nat.lt_succ_of_le hk⟩)) :
    entranceForwardRows T x w N = finiteStartTrianglePath N T a b d := by
  induction N generalizing x w with
  | zero =>
    -- At rank zero both constructions are the same scalar path.
    apply ContinuousMap.ext
    intro t
    rw [finiteStartTrianglePath_zero]
    simp only [entranceForwardRows]
    have hx0 := hx 0 le_rfl 0
    simp only [triangleEntry, lt_self_iff_false, dite_false] at hx0
    change WithLp.toLp 2 (fun _ : Fin 1 => x 0 0 + w 0 t) =
      WithLp.toLp 2 (fun _ : Fin 1 => a 0 + scalarArc 0 T (d 0) t)
    rw [hw 0 le_rfl]
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hindex : (⟨0, Nat.lt_succ_of_le (le_rfl : 0 ≤ 0)⟩ : Fin 1) = 0 :=
      Subsingleton.elim _ _
    rw [hindex]
    simpa only using congrArg (fun z : ℝ => z + scalarArc 0 T (d 0) t) hx0
  | succ N ih =>
    let lower := (triangleCoordinatesEquiv N).symm b
    have hb : triangleCoordinatesEquiv N lower = b :=
      (triangleCoordinatesEquiv N).apply_symm_apply b
    have hxl : ∀ k (hk : k ≤ N) (i : Fin (k + 1)), x k i =
        triangleEntry N lower.2 lower.1 ⟨k, Nat.lt_succ_of_le hk⟩ i := by
      intro k hk i
      rw [hx k (Nat.le_trans hk (Nat.le_succ N)) i, ← hb]
      exact triangleEntry_coordinate_split N a lower.1 lower.2
        ⟨k, Nat.lt_succ_of_le hk⟩ i
    have hwl : ∀ k (hk : k ≤ N), w k =
        scalarArc 0 T ((fun i : Fin (N + 1) => d i.castSucc) ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k hk
      exact hw k (Nat.le_trans hk (Nat.le_succ N))
    have hp := ih lower.2 lower.1 (fun i => d i.castSucc) x w hxl hwl
    have htop : x (N + 1) = a := by
      funext i
      have h := hx (N + 1) le_rfl i
      simpa only [triangleEntry, lt_self_iff_false, dite_false] using h
    -- The successor clauses apply the same row lift to the identified lower path.
    apply ContinuousMap.ext
    intro t
    rw [finiteStartTrianglePath_succ]
    simp only [entranceForwardRows, hp, htop, hw (N + 1) le_rfl]
    rfl

/-- O'Connell, Section 8: the forward finite-start rows converge on positive
windows under the hypotheses of `successive_rowLift_tendstoUniformlyOn`. -/
theorem entranceForwardRows_tendstoUniformlyOn (N : ℕ) (T : ℝ≥0) (ε : ℕ → ℝ)
    (x : ℕ → (k : ℕ) → Fin (k + 1) → ℝ)
    (w : ℕ → ℕ → C(Iic T, ℝ)) (f : InputPaths N) (B : ℝ)
    (he : ∀ n, 0 < ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n k, k ≤ N → ∀ j : Fin (k + 1),
      |x n k j - ((k : ℝ) - 2 * j.1) * Real.log (ε n)| ≤ B)
    (htrace : ∀ k, k ≤ N → Tendsto (fun n => (∑ j, x n k j) -
      (if k = 0 then 0 else ∑ j, x n (k - 1) j)) atTop (𝓝 0))
    (hpin : ∀ n k, k ≤ N → w n k ⟨0, T.2⟩ = 0)
    (hinput : ∀ j : Fin (N + 1), TendstoUniformly (fun n u => w n j.1 u)
      (fun u : Iic T => f j u.1) atTop) :
    ∀ k (hk : k ≤ N) (a : ℝ), 0 < a → ∀ j : Fin (k + 1),
      TendstoUniformlyOn (fun n (u : PositiveTime) =>
        entranceForwardRows T (x n) (w n) k (rowClamp T u.1) j)
        (logLift N (rowSlopes N k) (wordRemainder N (prefixWord N k hk) f)
          (Fin.castLE (Nat.succ_le_succ hk) j)) atTop
        {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
  -- The explicit forward definition satisfies the scalar and successor clauses.
  apply (successive_rowLift_tendstoUniformlyOn N T ε x
    (fun n k => entranceForwardRows T (x n) (w n) k) w f B
    he he0 hx htrace hpin hinput ?_ ?_).2
  · intro n t
    rfl
  · intro n k hk t j
    rfl

/-- Section 8: along every convergent sequence of centered triangles, each
free-row trace of the corresponding unshifted triangles tends to zero, by
`entranceShift_row_sum` and `whittaker_energy_minimum_row_sum`. -/
theorem entrance_row_sum_sequence_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) (k : Fin N) :
    Tendsto (fun n => ∑ i : Fin (k.val + 1),
      (v n - M n • entranceRho N) ⟨k, i⟩) atTop (𝓝 0) := by
  -- Continuity of the finite sum transfers convergence to the centered trace.
  have hs : Continuous (fun z : TriangleCoordinates N =>
      ∑ i : Fin (k.val + 1), z ⟨k, i⟩) :=
    continuous_finsetSum _ fun i _ => continuous_apply (⟨k, i⟩ :
      Σ j : Fin N, Fin (j.val + 1))
  have hsum := hs.continuousAt.tendsto.comp hv
  rw [whittaker_energy_minimum_row_sum N u hu k] at hsum
  -- The Weyl shift has zero trace, so the unshifted sum is the same.
  convert hsum using 1
  funext n
  have h := entranceShift_row_sum N (M n) (v n - M n • entranceRho N) k
  simpa only [entranceShift, sub_add_cancel, Function.comp_apply] using h.symm

/-- Section 8: every row trace in the literal triangle tends to zero when the
centered triangle tends to the minimum, using `entrance_row_sum_sequence_tendsto`
and `entranceRow_sum`. -/
theorem entrance_triangle_row_sum_sequence_tendsto (N : ℕ)
    (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) (k : Fin (N + 1)) :
    Tendsto (fun n => ∑ i : Fin (k.val + 1),
      triangleEntry N (entranceRow N (M n)) (v n - M n • entranceRho N) k i)
      atTop (𝓝 0) := by
  -- The terminal trace vanishes identically; free traces converge by continuity.
  refine Fin.lastCases ?_ (fun k => ?_) k
  · have hzero (n : ℕ) : (∑ i : Fin ((Fin.last N).val + 1),
        triangleEntry N (entranceRow N (M n)) (v n - M n • entranceRho N)
          (Fin.last N) i) = 0 := by
      simpa only [Fin.val_last, whittaker_zero_boundary_row_sum] using
        (entrance_terminal_row_sum N (M n) (v n - M n • entranceRho N))
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ))
      atTop (𝓝 0))
  · simpa only [triangleEntry, Fin.val_castSucc, dite_eq_left k.isLt] using
      entrance_row_sum_sequence_tendsto N u hu v M hv k

/-- Section 8: the differences of successive literal row traces vanish along
a centered convergent sequence, by `entrance_triangle_row_sum_sequence_tendsto`. -/
theorem entrance_triangle_trace_difference_sequence_tendsto (N : ℕ)
    (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) (k : ℕ) (hk : k ≤ N) :
    Tendsto (fun n =>
      (∑ i : Fin (k + 1), triangleEntry N (entranceRow N (M n))
        (v n - M n • entranceRho N) ⟨k, Nat.lt_succ_of_le hk⟩ i) -
      (if h : k = 0 then 0 else
        ∑ i : Fin (k - 1 + 1), triangleEntry N (entranceRow N (M n))
          (v n - M n • entranceRho N) ⟨k - 1, by omega⟩ i)) atTop (𝓝 0) := by
  -- Subtract the preceding trace, treating the first row separately.
  have hrow := entrance_triangle_row_sum_sequence_tendsto N u hu v M hv
    ⟨k, Nat.lt_succ_of_le hk⟩
  by_cases h : k = 0
  · simpa only [h, ↓reduceDIte, sub_zero] using hrow
  · have hprev := entrance_triangle_row_sum_sequence_tendsto N u hu v M hv
      ⟨k - 1, by omega⟩
    simpa only [h, ↓reduceDIte, sub_self] using hrow.sub hprev

/-- Section 8: a convergent centered triangle sequence has a uniform bound
on all of its free entries and its zero terminal row. -/
theorem entrance_centered_entries_sequence_bounded (N : ℕ)
    (u : TriangleCoordinates N) (v : ℕ → TriangleCoordinates N)
    (hv : Tendsto v atTop (𝓝 u)) :
    ∃ B : ℝ, ∀ n (k : Fin (N + 1)) (i : Fin (k.val + 1)),
      |triangleEntry N 0 (v n) k i| ≤ B := by
  -- A convergent sequence is bounded in the finite-coordinate sup norm.
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
  refine ⟨max B 0, fun n k i => ?_⟩
  by_cases hk : k.val < N
  · simp only [triangleEntry, dite_eq_left hk]
    exact (Real.norm_eq_abs _ ▸ (norm_le_pi_norm (v n) ⟨⟨k.val, hk⟩, i⟩)).trans
      ((hB (v n) ⟨n, rfl⟩).trans (le_max_left _ _))
  · simp only [triangleEntry, dite_eq_right hk, Pi.zero_apply, abs_zero]
    exact le_max_right _ _

/-- Section 8: the literal entrance rows satisfy the uniform centered bound
required by `successive_rowLift_tendstoUniformlyOn` with entrance scale
`exp (-M / 2)`. -/
theorem entrance_triangle_sweep_bound (N : ℕ)
    (u : TriangleCoordinates N) (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) :
    ∃ B : ℝ, ∀ n (k : Fin (N + 1)) (i : Fin (k.val + 1)),
      |triangleEntry N (entranceRow N (M n)) (v n - M n • entranceRho N) k i -
        ((k.val : ℝ) - 2 * i.val) * Real.log (Real.exp (-M n / 2))| ≤ B := by
  obtain ⟨B, hB⟩ := entrance_centered_entries_sequence_bounded N u v hv
  refine ⟨B, fun n k i => ?_⟩
  -- The logarithmic Weyl shift cancels the initial-row translation exactly.
  rw [triangleEntry_entrance_shift, Real.log_exp]
  have heq : triangleEntry N 0 (v n) k i - M n * ((k.val : ℝ) / 2 - i.val) -
      ((k.val : ℝ) - 2 * i.val) * (-M n / 2) = triangleEntry N 0 (v n) k i := by
    ring
  rw [heq]
  exact hB n k i

/-- Section 8: a centered convergent triangle sequence and a pinned fixed
driver give the finite-start top-row limit, by `entranceForwardRows_tendstoUniformlyOn`
and `entranceForwardRows_eq_finiteStartTrianglePath`. -/
theorem finiteStartTrianglePath_centered_tendstoUniformlyOn (N : ℕ) (T : ℝ≥0)
    (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) (hM : Tendsto M atTop atTop)
    (f : InputPaths N) (hf : ∀ i, f i 0 = 0)
    (a : ℝ) (ha : 0 < a) (j : Fin (N + 1)) :
    TendstoUniformlyOn (fun n (t : PositiveTime) =>
      finiteStartTrianglePath N T (entranceRow N (M n))
        (v n - M n • entranceRho N) f (rowClamp T t.1) j)
      (logLift N (rowSlopes N N) (wordRemainder N (transformWord N) f) j)
      atTop {t | a ≤ t.1 ∧ t.1 ≤ (T : ℝ)} := by
  -- Package the literal triangle entries and fixed pinned drivers as all rows.
  let x : ℕ → (k : ℕ) → Fin (k + 1) → ℝ := fun n k i =>
    if hk : k ≤ N then triangleEntry N (entranceRow N (M n))
      (v n - M n • entranceRho N) ⟨k, Nat.lt_succ_of_le hk⟩ i else 0
  let w : ℕ → ℕ → C(Iic T, ℝ) := fun _ k =>
    if hk : k ≤ N then scalarArc 0 T (f ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  let ε : ℕ → ℝ := fun n => Real.exp (-M n / 2)
  -- The entrance scale vanishes and centered entries give the uniform bound.
  have he0 : Tendsto ε atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_div, Function.comp_def] using
      (tendsto_neg_atTop_atBot.comp (hM.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  obtain ⟨B, hB⟩ := entrance_triangle_sweep_bound N u v M hv
  have hx : ∀ n k, k ≤ N → ∀ i : Fin (k + 1),
      |x n k i - ((k : ℝ) - 2 * i.1) * Real.log (ε n)| ≤ B := by
    intro n k hk i
    simpa only [x, ε, dite_eq_left hk] using hB n ⟨k, Nat.lt_succ_of_le hk⟩ i
  -- Every row-trace difference vanishes along the centered sequence.
  have htrace : ∀ k, k ≤ N → Tendsto (fun n => (∑ i, x n k i) -
      (if k = 0 then 0 else ∑ i, x n (k - 1) i)) atTop (𝓝 0) := by
    intro k hk
    by_cases hz : k = 0
    · simpa only [x, dite_eq_left hk, hz, ite_true, sub_zero] using
        entrance_triangle_row_sum_sequence_tendsto N u hu v M hv ⟨k, Nat.lt_succ_of_le hk⟩
    · have hk' : k - 1 ≤ N := by omega
      simpa only [x, dite_eq_left hk, dite_eq_left hk', hz, ite_false, dite_false] using
        entrance_triangle_trace_difference_sequence_tendsto N u hu v M hv k hk
  -- Pinning identifies each fixed scalar arc with the original driver on the horizon.
  have hpin : ∀ n k, k ≤ N → w n k ⟨0, T.2⟩ = 0 := by
    intro n k hk
    simp only [w, dite_eq_left hk, scalarArc, ContinuousMap.coe_mk, zero_add, sub_self]
  have hinput : ∀ i : Fin (N + 1), TendstoUniformly (fun n t => w n i.1 t)
      (fun t : Iic T => f i t.1) atTop := by
    intro i
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have heq : w 0 i.val = ⟨fun t : Iic T => f i t.1,
        (f i).continuous.comp continuous_subtype_val⟩ := by
      apply ContinuousMap.ext
      intro t
      simp only [w, dite_eq_left hi, scalarArc, ContinuousMap.coe_mk, zero_add, hf i, sub_zero]
    have hc : Tendsto (fun _ : ℕ => w 0 i.val) atTop (𝓝 (w 0 i.val)) := tendsto_const_nhds
    have ht := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hc)
    change TendstoUniformly (fun _ t => w 0 i.val t) (fun t : Iic T => f i t.1) atTop
    simpa only [heq, ContinuousMap.coe_mk] using ht
  -- Apply the sweep theorem and identify its last row with the recursive path.
  have h := entranceForwardRows_tendstoUniformlyOn N T ε x w f B
    (fun n => Real.exp_pos _) he0 hx htrace hpin hinput N le_rfl a ha j
  have hpath (n : ℕ) : entranceForwardRows T (x n) (w n) N =
      finiteStartTrianglePath N T (entranceRow N (M n))
        (v n - M n • entranceRho N) f := by
    apply entranceForwardRows_eq_finiteStartTrianglePath
    · intro k hk i
      simp only [x, dite_eq_left hk]
    · intro k hk
      simp only [w, dite_eq_left hk]
  simpa only [hpath, prefixWord_full, Fin.castLE_refl] using h

/-- The restriction of a finite-start top row to a positive compact window. -/
def entranceCompactPath (N : ℕ) (T : ℝ≥0) (δ : ℝ)
    (p : C(Iic T, EuclideanSpace ℝ (Fin (N + 1)))) :
    C(Icc δ (T : ℝ), Fin (N + 1) → ℝ) :=
  ⟨fun t i => p (rowClamp T t.1) i,
    continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp
      (p.continuous.comp ((rowClamp T).continuous.comp continuous_subtype_val))⟩

/-- The restriction of all curves of an OCY ensemble to a positive compact window. -/
def ocyCompactPath (N : ℕ) (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (p : EnsemblePaths N) : C(Icc δ (T : ℝ), Fin (N + 1) → ℝ) :=
  ⟨fun t i => p i ⟨t.1, lt_of_lt_of_le hδ t.2.1⟩,
    continuous_pi fun i => (p i).continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩

/-- O'Connell, Section 8 recursion and Proposition 8.3: the compact restriction
of a finite-start row is measurable, by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_entranceCompactPath (N : ℕ) (T : ℝ≥0) (δ : ℝ) :
    Measurable (entranceCompactPath N T δ) := by
  -- Evaluation at each time and coordinate is measurable.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : C(Iic T, EuclideanSpace ℝ (Fin (N + 1))) =>
    p (rowClamp T t.1) i)
  exact (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable.comp
    (ContinuousMap.measurable_eval (rowClamp T t.1))

/-- The entrance-limit step in the proof of O'Connell's Theorem 3.1: the compact
restriction of an ensemble is measurable, by `ContinuousMap.measurable_iff_eval`. -/
theorem measurable_ocyCompactPath (N : ℕ) (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    Measurable (ocyCompactPath N T δ hδ) := by
  -- Evaluation at each time and coordinate is measurable.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : EnsemblePaths N =>
    p i ⟨t.1, lt_of_lt_of_le hδ t.2.1⟩)
  exact (ContinuousMap.measurable_eval (⟨t.1, lt_of_lt_of_le hδ t.2.1⟩ : PositiveTime)).comp
    (measurable_pi_apply i)

/-- O'Connell, Section 8: the compact top-row paths converge to all curves of
the unique OCY transform, by `finiteStartTrianglePath_centered_tendstoUniformlyOn`
and `transform_full`. -/
theorem finiteStartTrianglePath_centered_compact_tendsto (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (v : ℕ → TriangleCoordinates N) (M : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 u)) (hM : Tendsto M atTop atTop)
    (f : InputPaths N) (hf : ∀ i, f i 0 = 0) (F : OCYTransform N) :
    Tendsto (fun n => entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (M n))
        (v n - M n • entranceRho N) f)) atTop (𝓝 (ocyCompactPath N T δ hδ (F.1 f))) := by
  -- Uniqueness identifies the normalized sweep with the approved transform.
  have hF : F.1 f = logLift N (rowSlopes N N)
      (wordRemainder N (transformWord N) f) :=
    transform_steps_unique N _ _ _ _ (F.2 f) (transform_full N f)
  rw [hF]
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hi : ∀ i : Fin (N + 1), ∀ᶠ n in atTop, ∀ t : Icc δ (T : ℝ),
      dist (finiteStartTrianglePath N T (entranceRow N (M n))
        (v n - M n • entranceRho N) f (rowClamp T t.1) i)
        (logLift N (rowSlopes N N) (wordRemainder N (transformWord N) f) i
          ⟨t.1, lt_of_lt_of_le hδ t.2.1⟩) < ε := by
    intro i
    have h := Metric.tendstoUniformlyOn_iff.mp
      (finiteStartTrianglePath_centered_tendstoUniformlyOn N T u hu v M hv hM f hf δ hδ i) ε hε
    filter_upwards [h] with n hn t
    simpa only [dist_comm] using hn ⟨t.1, lt_of_lt_of_le hδ t.2.1⟩ ⟨t.2.1, t.2.2⟩
  -- Finitely many coordinate estimates combine in the sup metric.
  filter_upwards [Filter.eventually_all.2 hi] with n hn t
  apply (dist_pi_lt_iff hε).2
  intro i
  simpa only [ocyCompactPath, entranceCompactPath, ContinuousMap.coe_mk, dist_comm] using hn i t

/-- Section 8: the actual finite-start compact path converges jointly as the
natural entrance parameter grows and the centered triangle approaches the
minimum, by `finiteStartTrianglePath_centered_compact_tendsto`. -/
theorem finiteStartTrianglePath_centered_compact_prod_tendsto (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (f : InputPaths N) (hf : ∀ i, f i 0 = 0) (F : OCYTransform N) :
    Tendsto (fun q : ℕ × TriangleCoordinates N => entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (q.1 : ℝ))
        (q.2 - (q.1 : ℝ) • entranceRho N) f)) (atTop ×ˢ 𝓝 u)
      (𝓝 (ocyCompactPath N T δ hδ (F.1 f))) := by
  -- Countable generation reduces the product-filter limit to sequences.
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hM : Tendsto (fun n => (q n).1) atTop atTop := tendsto_fst.comp hq
  have hv : Tendsto (fun n => (q n).2) atTop (𝓝 u) := tendsto_snd.comp hq
  have hMr : Tendsto (fun n => ((q n).1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  -- Each sequence has the two limits required by the deterministic theorem.
  exact finiteStartTrianglePath_centered_compact_tendsto N T δ hδ u hu
    (fun n => (q n).2) (fun n => ((q n).1 : ℝ)) hv hMr f hf F

/-- Section 8: the shifted entrance triangle lies outside any fixed ball
around the energy minimum with vanishing probability, by
`shifted_entranceLaw_closed_tendsto_zero`. -/
theorem shifted_entranceLaw_ball_compl_tendsto_zero (N : ℕ)
    (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun M : ℕ => (Measure.map (entranceShift N (M : ℝ))
      (entranceLaw N (entranceRow N (M : ℝ)) 1)) (Metric.ball u r)ᶜ)
      atTop (𝓝 0) := by
  -- The complement is closed and excludes the minimizer; restrict to natural starts.
  exact (shifted_entranceLaw_closed_tendsto_zero N u hu _
    Metric.isOpen_ball.isClosed_compl (by simpa only [mem_compl_iff, not_not,
      Metric.mem_ball, dist_self] using hr)).comp
      tendsto_natCast_atTop_atTop

end PathLaws.Polymer.OCY
