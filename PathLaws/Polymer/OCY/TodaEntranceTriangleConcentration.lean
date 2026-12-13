module

public import PathLaws.Polymer.OCY.TodaEntranceEnergyShift
public import PathLaws.Polymer.OCY.TodaEntranceEnergyMinimum
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba

@[expose] public section

/-! # Concentration of the Toda entrance triangle

Source: O'Connell, Section 8, between equation `ae` and Theorem `gmy`.
-/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PathLaws.Polymer.OCY

/-- Section 8: every closed set excluding the zero-boundary energy minimizer
has a positive energy gap, by `isCompact_whittaker_energy_sublevel` and
`existsUnique_whittaker_energy_minimum`. -/
theorem whittaker_energy_gap (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (s : Set (TriangleCoordinates N)) (hs : IsClosed s) (hus : u ∉ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ s,
      whittakerEnergy N 0 u + δ ≤ whittakerEnergy N 0 v := by
  let f : TriangleCoordinates N → ℝ := fun v => whittakerEnergy N 0 v
  let K := {v | f v ≤ f u + 1} ∩ s
  have hc : Continuous f :=
    (contDiff_whittaker_energy N).continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact K :=
    (isCompact_whittaker_energy_sublevel N (f u + 1)).inter_right hs
  -- Minimize on the portion of the closed set in a compact sublevel.
  by_cases hK : K.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn hK hc.continuousOn
    have hne : w ≠ u := by
      intro h
      subst w
      exact hus hw.2
    have hstrict : f u < f w := by
      apply lt_of_le_of_ne (hu w)
      intro heq
      have hwmin : ∀ v, f w ≤ f v := by
        intro v
        change whittakerEnergy N 0 w ≤ whittakerEnergy N 0 v
        rw [← heq]
        exact hu v
      obtain ⟨z, _, hz⟩ := existsUnique_whittaker_energy_minimum N
      exact hne ((hz w hwmin).trans (hz u hu).symm)
    refine ⟨min (f w - f u) 1, lt_min (sub_pos.mpr hstrict) zero_lt_one, ?_⟩
    intro v hv
    change f u + min (f w - f u) 1 ≤ f v
    by_cases hvK : v ∈ K
    · have h := hmin hvK
      change f w ≤ f v at h
      have hδ := min_le_left (f w - f u) (1 : ℝ)
      linarith only [h, hδ]
    · have hvbig : f u + 1 < f v := by
        by_contra h
        exact hvK ⟨le_of_not_gt h, hv⟩
      have hδ := min_le_right (f w - f u) (1 : ℝ)
      linarith only [hvbig, hδ]
  · -- If the intersection is empty, the unit gap works throughout the set.
    refine ⟨1, zero_lt_one, ?_⟩
    intro v hv
    change f u + 1 ≤ f v
    have hvbig : f u + 1 < f v := by
      by_contra h
      exact hK ⟨v, le_of_not_gt h, hv⟩
    exact hvbig.le

/-- Section 8: on a set with an energy gap, the unnormalized mass at inverse
temperature `β` is bounded by the unit-temperature mass times the exponential
gap factor, using `entranceWeight_lintegral_pos_lt_top`. -/
theorem entranceWeight_outside_bound (N : ℕ) (u : TriangleCoordinates N)
    (s : Set (TriangleCoordinates N)) (hs : MeasurableSet s) (δ β : ℝ) (hβ : 1 ≤ β)
    (hgap : ∀ v ∈ s, whittakerEnergy N 0 u + δ ≤ whittakerEnergy N 0 v) :
    (∫⁻ v in s, entranceWeight N 0 β v) ≤
      ENNReal.ofReal (Real.exp (-(β - 1) * (whittakerEnergy N 0 u + δ))) *
        ∫⁻ v, entranceWeight N 0 1 v := by
  let c := ENNReal.ofReal (Real.exp (-(β - 1) * (whittakerEnergy N 0 u + δ)))
  -- Factor out the gap-dependent exponential from the density on the set.
  have hpoint (v : TriangleCoordinates N) (hv : v ∈ s) :
      entranceWeight N 0 β v ≤ c * entranceWeight N 0 1 v := by
    have he : -β * whittakerEnergy N 0 v ≤
        -(β - 1) * (whittakerEnergy N 0 u + δ) +
          -(1 : ℝ) * whittakerEnergy N 0 v := by
      have h := mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr (hgap v hv))
      nlinarith only [h]
    dsimp [entranceWeight, c]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
  calc
    _ ≤ ∫⁻ v in s, c * entranceWeight N 0 1 v :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hs fun v hv => hpoint v hv)
    _ = c * ∫⁻ v in s, entranceWeight N 0 1 v :=
      lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ ≤ c * ∫⁻ v, entranceWeight N 0 1 v :=
      mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

/-- Section 8: a small ball about any triangle has positive finite volume and
gives the stated lower bound for the normalization, by continuity of the
energy `contDiff_whittaker_energy`. -/
theorem entranceWeight_normalizer_lower_bound (N : ℕ) (u : TriangleCoordinates N)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ 0 < volume (Metric.ball u r) ∧
      volume (Metric.ball u r) < ∞ ∧ ∀ β : ℝ, 0 ≤ β →
        ENNReal.ofReal (Real.exp (-β * (whittakerEnergy N 0 u + δ / 2))) *
          volume (Metric.ball u r) ≤ ∫⁻ v, entranceWeight N 0 β v := by
  -- Continuity bounds the energy on a sufficiently small ball.
  have hc : Continuous (fun v : TriangleCoordinates N => whittakerEnergy N 0 v) :=
    (contDiff_whittaker_energy N).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := (Metric.continuousAt_iff.mp hc.continuousAt) (δ / 2) (by linarith)
  refine ⟨r, hr, Metric.measure_ball_pos volume u hr, measure_ball_lt_top, ?_⟩
  intro β hβ
  let c := ENNReal.ofReal (Real.exp (-β * (whittakerEnergy N 0 u + δ / 2)))
  have hpoint (v : TriangleCoordinates N) (hv : v ∈ Metric.ball u r) :
      c ≤ entranceWeight N 0 β v := by
    have hd := hball hv
    rw [Real.dist_eq] at hd
    have he : whittakerEnergy N 0 v ≤ whittakerEnergy N 0 u + δ / 2 := by
      have := (abs_lt.mp hd).2
      linarith only [this]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hβ)
  -- Integrate the constant lower bound over the ball and enlarge the domain.
  calc
    _ = ∫⁻ _ in Metric.ball u r, c := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ v in Metric.ball u r, entranceWeight N 0 β v :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hpoint)
    _ ≤ ∫⁻ v, entranceWeight N 0 β v :=
      lintegral_mono' Measure.restrict_le_self le_rfl

/-- Section 8: a closed set away from the unique minimum has exponentially
small normalized mass, by `whittaker_energy_gap`,
`entranceWeight_outside_bound`, and `entranceWeight_normalizer_lower_bound`. -/
theorem entranceLaw_closed_tail (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (s : Set (TriangleCoordinates N)) (hs : IsClosed s) (hus : u ∉ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ 0 < volume (Metric.ball u r) ∧
      volume (Metric.ball u r) < ∞ ∧ ∀ β : ℝ, 1 ≤ β →
        entranceLaw N 0 β s ≤
          ((∫⁻ v, entranceWeight N 0 1 v) * (volume (Metric.ball u r))⁻¹) *
            ENNReal.ofReal (Real.exp (whittakerEnergy N 0 u + δ - β * δ / 2)) := by
  -- The energy gap and the ball lower bound are uniform in inverse temperature.
  obtain ⟨δ, hδ, hgap⟩ := whittaker_energy_gap N u hu s hs hus
  obtain ⟨r, hr, hvpos, hvfinite, hlower⟩ :=
    entranceWeight_normalizer_lower_bound N u δ hδ
  refine ⟨δ, hδ, r, hr, hvpos, hvfinite, ?_⟩
  intro β hβ
  have hupper := entranceWeight_outside_bound N u s hs.measurableSet δ β hβ hgap
  have hlo := hlower β (le_trans zero_le_one hβ)
  -- Divide the outside bound by the lower bound on the normalizer.
  have hmain : entranceLaw N 0 β s ≤
      (ENNReal.ofReal (Real.exp (-β * (whittakerEnergy N 0 u + δ / 2))) *
        volume (Metric.ball u r))⁻¹ *
        (ENNReal.ofReal (Real.exp (-(β - 1) * (whittakerEnergy N 0 u + δ))) *
          ∫⁻ v, entranceWeight N 0 1 v) := by
    rw [entranceLaw, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ hs.measurableSet]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr hlo) hupper
  refine hmain.trans_eq ?_
  -- Cancel the common minimum-energy contribution in the exponential ratio.
  rw [ENNReal.mul_inv (Or.inr hvfinite.ne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  have he : -(-β * (whittakerEnergy N 0 u + δ / 2)) +
      -(β - 1) * (whittakerEnergy N 0 u + δ) =
        whittakerEnergy N 0 u + δ - β * δ / 2 := by ring
  calc
    _ = ((∫⁻ v, entranceWeight N 0 1 v) * (volume (Metric.ball u r))⁻¹) *
        (ENNReal.ofReal (Real.exp (-(-β * (whittakerEnergy N 0 u + δ / 2)))) *
          ENNReal.ofReal (Real.exp (-(β - 1) * (whittakerEnergy N 0 u + δ)))) := by
            ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, he]

/-- Section 8: the zero-boundary entrance law concentrates at its energy
minimum as the inverse temperature tends to infinity, by
`entranceLaw_closed_tail`. -/
theorem entranceLaw_closed_tendsto_zero (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (s : Set (TriangleCoordinates N)) (hs : IsClosed s) (hus : u ∉ s) :
    Tendsto (fun β : ℝ => entranceLaw N 0 β s) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, r, _, hvpos, _, htail⟩ := entranceLaw_closed_tail N u hu s hs hus
  let C := (∫⁻ v, entranceWeight N 0 1 v) * (volume (Metric.ball u r))⁻¹
  have hC : C ≠ ∞ := by
    apply ENNReal.mul_ne_top (entranceWeight_lintegral_pos_lt_top N 0 1 zero_lt_one).2.ne
    exact ENNReal.inv_ne_top.mpr hvpos.ne'
  -- The exponential factor tends to zero as the inverse temperature grows.
  have hexp : Tendsto (fun β : ℝ =>
      ENNReal.ofReal (Real.exp (whittakerEnergy N 0 u + δ - β * δ / 2))) atTop (𝓝 0) := by
    have harg : Tendsto (fun β : ℝ => whittakerEnergy N 0 u + δ - β * δ / 2)
        atTop atBot := by
      have h := (tendsto_const_mul_atBot_of_neg (show -(δ / 2) < 0 by linarith)).mpr
        (tendsto_id : Tendsto (fun β : ℝ => β) atTop atTop)
      convert tendsto_atBot_add_const_left _ (whittakerEnergy N 0 u + δ) h using 1
      ext β
      simp only [id_eq]
      ring
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp harg)
  have hbound : Tendsto (fun β : ℝ => C *
      ENNReal.ofReal (Real.exp (whittakerEnergy N 0 u + δ - β * δ / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hexp (Or.inr hC)
  -- Squeeze the mass between zero and the exponential bound eventually.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    exact htail β hβ

/-- Section 8: after the Weyl translation, the literal entrance law puts
vanishing mass on every closed set excluding the minimizer, using
`entranceLaw_map`. -/
theorem shifted_entranceLaw_closed_tendsto_zero (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (s : Set (TriangleCoordinates N)) (hs : IsClosed s) (hus : u ∉ s) :
    Tendsto (fun M : ℝ => (Measure.map (entranceShift N M)
      (entranceLaw N (entranceRow N M) 1)) s) atTop (𝓝 0) := by
  -- The change of variables identifies the laws at β = exp(M/2).
  have hβ : Tendsto (fun M : ℝ => Real.exp (M / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  simpa only [entranceLaw_map, Function.comp_def] using
    (entranceLaw_closed_tendsto_zero N u hu s hs hus).comp hβ

/-- Section 8: every continuous observable of the shifted triangle converges
in probability to its value at the minimum, by
`shifted_entranceLaw_closed_tendsto_zero`. -/
theorem shifted_entranceLaw_observable_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (f : TriangleCoordinates N → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M : ℝ => (Measure.map (entranceShift N M)
      (entranceLaw N (entranceRow N M) 1)) {v | ε ≤ |f v - f u|}) atTop (𝓝 0) := by
  -- The complement of the observable's ε-neighborhood is closed and misses u.
  apply shifted_entranceLaw_closed_tendsto_zero N u hu
  · exact isClosed_le continuous_const ((hf.sub continuous_const).abs)
  · simp only [mem_ofPred_eq, sub_self, abs_zero, not_le]
    exact hε

/-- Section 8: the first-row scalar of the literal entrance triangle tends to
zero in probability, by `whittaker_energy_minimum_first_row` and
`entrance_first_row`. -/
theorem entranceLaw_first_row_tendsto (N : ℕ) (u : TriangleCoordinates (N + 1))
    (hu : ∀ v, whittakerEnergy (N + 1) 0 u ≤ whittakerEnergy (N + 1) 0 v)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M : ℝ => (entranceLaw (N + 1) (entranceRow (N + 1) M) 1)
      {v | ε ≤ |v ⟨0, 0⟩|}) atTop (𝓝 0) := by
  -- The first coordinate is invariant under the Weyl translation.
  have h := shifted_entranceLaw_observable_tendsto (N + 1) u hu
    (fun v => v ⟨0, 0⟩)
      (continuous_apply (⟨0, 0⟩ : Σ k : Fin (N + 1), Fin (k.1 + 1))) ε hε
  have hu0 := whittaker_energy_minimum_first_row N u hu
  simp only [hu0, sub_zero] at h
  have heq (M : ℝ) :
      (Measure.map (entranceShift (N + 1) M)
        (entranceLaw (N + 1) (entranceRow (N + 1) M) 1))
          {v | ε ≤ |v ⟨0, 0⟩|} =
      (entranceLaw (N + 1) (entranceRow (N + 1) M) 1) {v | ε ≤ |v ⟨0, 0⟩|} := by
    have hm : Measurable (entranceShift (N + 1) M) :=
      (continuous_id.add continuous_const).measurable
    rw [Measure.map_apply hm
      (isClosed_le continuous_const
        (continuous_apply (⟨0, 0⟩ : Σ k : Fin (N + 1), Fin (k.1 + 1))).abs).measurableSet]
    congr 1
    ext v
    simp [entranceShift, entranceRho]
  simpa only [heq] using h

/-- Section 8: every lower-to-right-parent difference in the literal entrance
triangle tends to negative infinity in probability, including terminal-row
parents, by `entrance_right_difference`. -/
theorem entranceLaw_right_difference_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (k : Fin N) (i : Fin (k.1 + 1)) (a : ℝ) :
    Tendsto (fun M : ℝ => (entranceLaw N (entranceRow N M) 1)
      {v | a ≤ v ⟨k, i⟩ - triangleEntry N (entranceRow N M) v k.succ i.succ})
      atTop (𝓝 0) := by
  let f : TriangleCoordinates N → ℝ := fun v =>
    v ⟨k, i⟩ - triangleEntry N 0 v k.succ i.succ
  have hf : Continuous f := by
    have he : Continuous (fun v : TriangleCoordinates N => triangleEntry N 0 v k.succ i.succ) := by
      unfold triangleEntry
      split
      · exact continuous_apply _
      · exact continuous_const
    exact (continuous_apply _).sub he
  have hconv := shifted_entranceLaw_observable_tendsto N u hu f hf 1 zero_lt_one
  -- Once M is large, exceeding a forces the shifted edge away from its limit.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_ge_atTop (2 * (f u - a + 1))] with M hM
    have hm : Measurable (entranceShift N M) :=
      (continuous_id.add continuous_const).measurable
    have hs : MeasurableSet {v | (1 : ℝ) ≤ |f v - f u|} :=
      (isClosed_le continuous_const (hf.sub continuous_const).abs).measurableSet
    rw [Measure.map_apply hm hs]
    apply MeasureTheory.measure_mono
    intro v hv
    have hid := entrance_right_difference N M (entranceShift N M v) k i
    have hcancel : entranceShift N M v - M • entranceRho N = v := by
      simp [entranceShift]
    rw [hcancel] at hid
    change a ≤ v ⟨k, i⟩ - triangleEntry N (entranceRow N M) v k.succ i.succ at hv
    change 1 ≤ |f (entranceShift N M v) - f u|
    have hbound : 1 ≤ f (entranceShift N M v) - f u := by
      change a ≤ _ at hv
      dsimp only [f] at *
      linarith only [hv, hid, hM]
    exact hbound.trans (le_abs_self _)

/-- Section 8: the exponential of each lower-to-right-parent difference tends
to zero in probability, by `entranceLaw_right_difference_tendsto`. -/
theorem entranceLaw_right_exponential_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (k : Fin N) (i : Fin (k.1 + 1)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M : ℝ => (entranceLaw N (entranceRow N M) 1)
      {v | ε ≤ Real.exp (v ⟨k, i⟩ -
        triangleEntry N (entranceRow N M) v k.succ i.succ)}) atTop (𝓝 0) := by
  -- Taking logarithms identifies the event with an edge-difference threshold.
  have h := entranceLaw_right_difference_tendsto N u hu k i (Real.log ε)
  have heq (M : ℝ) :
      {v : TriangleCoordinates N | ε ≤ Real.exp (v ⟨k, i⟩ -
        triangleEntry N (entranceRow N M) v k.succ i.succ)} =
      {v | Real.log ε ≤ v ⟨k, i⟩ -
        triangleEntry N (entranceRow N M) v k.succ i.succ} := by
    ext v
    exact (Real.log_le_iff_le_exp hε).symm
  simpa only [heq] using h

/-- Section 8: the shifted literal entrance probability measures converge
weakly to the Dirac mass at the unique energy minimum, by
`shifted_entranceLaw_closed_tendsto_zero` and the closed-set Portmanteau theorem. -/
theorem shifted_entranceLaw_weak_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v) :
    @Tendsto ℝ (ProbabilityMeasure (TriangleCoordinates N)) (fun M : ℝ => (⟨Measure.map (entranceShift N M)
      (entranceLaw N (entranceRow N M) 1), by
        rw [entranceLaw_map]
        exact entranceLaw_probability N 0 (Real.exp (M / 2)) (Real.exp_pos _)⟩ :
      ProbabilityMeasure (TriangleCoordinates N))) atTop (𝓝 (diracProba u)) := by
  -- Use the closed-set criterion for weak convergence of probability measures.
  apply tendsto_of_forall_isClosed_limsup_le'
  intro s hs
  by_cases hus : u ∈ s
  · -- A closed set containing the limit has Dirac mass one.
    rw [diracProba_toMeasure_apply_of_mem hus]
    apply Filter.limsup_le_of_le (by isBoundedDefault)
    exact Filter.Eventually.of_forall fun M => by
      change (Measure.map (entranceShift N M) (entranceLaw N (entranceRow N M) 1)) s ≤ 1
      have := entranceLaw_probability N 0 (Real.exp (M / 2)) (Real.exp_pos _)
      rw [entranceLaw_map]
      exact prob_le_one
  · -- A closed set missing the limit has vanishing mass by the energy tail.
    change Filter.limsup (fun M : ℝ =>
      (Measure.map (entranceShift N M) (entranceLaw N (entranceRow N M) 1)) s)
        atTop ≤ (diracProba u).toMeasure s
    have h := shifted_entranceLaw_closed_tendsto_zero N u hu s hs hus
    have he : Filter.limsup (fun M : ℝ =>
        (Measure.map (entranceShift N M) (entranceLaw N (entranceRow N M) 1)) s)
        atTop = 0 := h.limsup_eq
    rw [he]
    exact bot_le

/-- Section 8: the centered Weyl vector has zero sum on every row. -/
theorem entrance_weyl_row_sum (n : ℕ) :
    (∑ i : Fin (n + 1), ((n : ℝ) / 2 - i.val)) = 0 := by
  -- Reversing a row negates every centered Weyl coordinate.
  have hr (i : Fin (n + 1)) : (n : ℝ) / 2 - (i.rev.val : ℝ) =
      -((n : ℝ) / 2 - i.val) := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hrev : i.rev.val = n - i.val := by
      simp only [Fin.val_rev]
      omega
    rw [hrev, Nat.cast_sub hi]
    ring
  have hsum : (∑ i : Fin (n + 1), ((n : ℝ) / 2 - i.val)) =
      -(∑ i : Fin (n + 1), ((n : ℝ) / 2 - i.val)) := by
    calc
      _ = ∑ i : Fin (n + 1), ((n : ℝ) / 2 - i.rev.val) := by
        simpa only [Fin.revPerm_apply] using
          (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
            (fun i => (n : ℝ) / 2 - i.val)).symm
      _ = _ := by simp only [hr, Finset.sum_neg_distrib]
  linarith only [hsum]

/-- Section 8: every free row of the zero-boundary energy minimizer has zero
trace, by `whittaker_energy_minimum_reverse_neg`. -/
theorem whittaker_energy_minimum_row_sum (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v) (k : Fin N) :
    (∑ i : Fin (k.val + 1), u ⟨k, i⟩) = 0 := by
  -- Reverse the finite sum and use the symmetry of the unique minimizer.
  have hsym := whittaker_energy_minimum_reverse_neg N u hu
  have hsum : (∑ i : Fin (k.val + 1), u ⟨k, i⟩) =
      -(∑ i : Fin (k.val + 1), u ⟨k, i⟩) := by
    calc
      _ = ∑ i : Fin (k.val + 1), u ⟨k, i.rev⟩ := by
        simpa only [Fin.revPerm_apply] using
          (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k.val + 1)))
            (fun i => u ⟨k, i⟩)).symm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrFun hsym ⟨k, i⟩
        change -u ⟨k, i.rev⟩ = u ⟨k, i⟩ at hi
        linarith only [hi]
  linarith only [hsum]

/-- Section 8: Weyl translation preserves every free row trace, by
`entrance_weyl_row_sum`. -/
theorem entranceShift_row_sum (N : ℕ) (M : ℝ) (v : TriangleCoordinates N) (k : Fin N) :
    (∑ i : Fin (k.val + 1), entranceShift N M v ⟨k, i⟩) =
      ∑ i : Fin (k.val + 1), v ⟨k, i⟩ := by
  -- The shift contribution is the scalar multiple of a zero Weyl-row sum.
  simp only [entranceShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, entranceRho,
    Finset.sum_add_distrib, ← Finset.mul_sum, entrance_weyl_row_sum, mul_zero, add_zero]

/-- Section 8: the terminal row `entranceRow` also has zero trace, by
`entrance_weyl_row_sum`. -/
theorem entranceRow_sum (N : ℕ) (M : ℝ) :
    (∑ i : Fin (N + 1), entranceRow N M i) = 0 := by
  -- Factor out the common scalar from the centered Weyl row.
  simp only [entranceRow, ← Finset.mul_sum, entrance_weyl_row_sum, mul_zero]

/-- Section 8: the fixed zero boundary has zero row trace, using
`triangleEntry` on the terminal row. -/
theorem whittaker_zero_boundary_row_sum (N : ℕ) (u : TriangleCoordinates N) :
    (∑ i : Fin (N + 1), triangleEntry N 0 u (Fin.last N) i) = 0 := by
  -- All entries of the terminal row are the fixed zero boundary.
  simp [triangleEntry]

/-- Section 8: the literal terminal-row trace equals the shifted zero-boundary
trace, by `entranceRow_sum` and `whittaker_zero_boundary_row_sum`. -/
theorem entrance_terminal_row_sum (N : ℕ) (M : ℝ) (v : TriangleCoordinates N) :
    (∑ i : Fin (N + 1), triangleEntry N (entranceRow N M) v (Fin.last N) i) =
      ∑ i : Fin (N + 1), triangleEntry N 0 (entranceShift N M v) (Fin.last N) i := by
  -- Both terminal-row sums vanish.
  simp [triangleEntry, entranceRow_sum]

/-- Section 8: every free-row trace of the literal entrance triangle tends to
zero in probability, by `whittaker_energy_minimum_row_sum` and
`entranceShift_row_sum`. -/
theorem entranceLaw_row_sum_tendsto (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (k : Fin N) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M : ℝ => (entranceLaw N (entranceRow N M) 1)
      {v | ε ≤ |∑ i : Fin (k.val + 1), v ⟨k, i⟩|}) atTop (𝓝 0) := by
  let f : TriangleCoordinates N → ℝ := fun v => ∑ i : Fin (k.val + 1), v ⟨k, i⟩
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_apply (⟨k, i⟩ : Σ j : Fin N, Fin (j.val + 1))
  have h := shifted_entranceLaw_observable_tendsto N u hu f hf ε hε
  have hu0 : f u = 0 := whittaker_energy_minimum_row_sum N u hu k
  simp only [hu0, sub_zero] at h
  -- The event is unchanged by the Weyl translation of the free row.
  have heq (M : ℝ) :
      (Measure.map (entranceShift N M) (entranceLaw N (entranceRow N M) 1))
          {v | ε ≤ |f v|} =
        (entranceLaw N (entranceRow N M) 1) {v | ε ≤ |f v|} := by
    have hm : Measurable (entranceShift N M) :=
      (continuous_id.add continuous_const).measurable
    have hs : MeasurableSet {v | ε ≤ |f v|} :=
      (isClosed_le continuous_const hf.abs).measurableSet
    rw [Measure.map_apply hm hs]
    congr 1
    ext v
    change (ε ≤ |f (entranceShift N M v)|) ↔ ε ≤ |f v|
    dsimp only [f]
    rw [entranceShift_row_sum]
  simpa only [heq, f] using h

end PathLaws.Polymer.OCY

end
