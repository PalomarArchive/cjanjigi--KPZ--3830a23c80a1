module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactStochastic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- The potential and weighted correction have their integral certificates at
all compact starts, by `toda_row_lift_weighted_correction_tendsto` (internal
label `toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_correction_integrable (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (z : TodaState (n + 1) × TodaState n)
        (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun z (t : ℝ≥0) (v : Ω) =>
      F t z.1 (p z t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩
    let X' := fun z (t : ℝ≥0) (v : Ω) =>
      z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1))
    let Y := fun z (t : ℝ≥0) (v : Ω) => ((fun i => z.2 i + v.1 i t) : TodaState n)
    let R := fun z (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y z t v) / ψ z.2
    let g := fun z (t : ℝ≥0) (v : Ω) => R z t v *
      (f (X z t v, Y z t v) - f (X' z t v, Y z t v))
    (∀ z ∈ S, ∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ z ∈ S, ∀ t : ℝ≥0, 0 < t → Integrable (g z t) μ) := by
  classical
  intro Ω μ F p X X' Y R g
  constructor
  · intro z _
    exact (toda_row_lift_weighted_correction_tendsto n ψ
      (whittaker_values_ground_state n ψ hψ).1.continuous z (hψ z.2).2.1
      W hW f hf hfc).1
  · intro z _
    exact (toda_row_lift_weighted_correction_tendsto n ψ
      (whittaker_values_ground_state n ψ hψ).1.continuous z (hψ z.2).2.1
      W hW f hf hfc).2.1


/-- An integrated local error and its discarded tail, using
`norm_setIntegral_le_of_norm_le_const_ae'` and `integral_add_compl`
(internal label `toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_integrated_local_error_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E)
    (g : Ω → ℝ) (hg : Integrable g μ) (t ε C D q c : ℝ)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : |c| ≤ D) (hq : μ.real E ≤ q)
    (hgood : ∀ᵐ v ∂μ, v ∈ Eᶜ → |g v - t * c| ≤ ε * t)
    (hbad : ∀ v ∈ E, |g v| ≤ C) :
    |(∫ v, g v ∂μ) - t * c| ≤ ε * t + (C + t * D) * q := by
  let h : Ω → ℝ := fun v => g v - t * c
  have hi : Integrable h μ := hg.sub (integrable_const _)
  have hlocal : ‖∫ v in Eᶜ, h v ∂μ‖ ≤ ε * t := by
    have hb := norm_setIntegral_le_of_norm_le_const_ae' (f := h)
      (measure_lt_top μ Eᶜ) hgood
    have hm : ε * t * μ.real Eᶜ ≤ ε * t * 1 :=
      mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := Eᶜ)) (mul_nonneg hε ht)
    exact hb.trans (by simpa using hm)
  have htail : ‖∫ v in E, h v ∂μ‖ ≤ (C + t * D) * q := by
    have hb := norm_setIntegral_le_of_norm_le_const (f := h) (measure_lt_top μ E)
      (fun v hv => by
        change |g v - t * c| ≤ C + t * D
        calc
          _ ≤ |g v| + |t * c| := abs_sub _ _
          _ ≤ C + t * D := by
            rw [abs_mul, abs_of_nonneg ht]
            exact add_le_add (hbad v hv) (mul_le_mul_of_nonneg_left hc ht))
    exact hb.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hsum := (norm_add_le (∫ v in E, h v ∂μ) (∫ v in Eᶜ, h v ∂μ)).trans
    (add_le_add htail hlocal)
  rw [integral_add_compl hE hi] at hsum
  have heq : (∫ v, h v ∂μ) = (∫ v, g v ∂μ) - t * c := by
    rw [show h = fun v => g v - t * c from rfl, integral_sub hg (integrable_const _)]
    simp
  rw [heq, Real.norm_eq_abs] at hsum
  linarith

/-- Compact-uniform weighted correction, from
`toda_row_lift_compact_weighted_local_expansion` and
`row_lift_max_tail_div_time_tendsto` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_weighted_correction_compact_uniform (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (z : TodaState (n + 1) × TodaState n)
        (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun z (t : ℝ≥0) (v : Ω) =>
      F t z.1 (p z t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩
    let X' := fun z (t : ℝ≥0) (v : Ω) =>
      z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1))
    let Y := fun z (t : ℝ≥0) (v : Ω) => ((fun i => z.2 i + v.1 i t) : TodaState n)
    let R := fun z (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y z t v) / ψ z.2
    let b := fun (z : TodaState (n + 1) × TodaState n) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d := fun z => (Fin.snoc (b z) 0 : TodaState (n + 1)) - Fin.cons 0 (b z)
    let g := fun z (t : ℝ≥0) (v : Ω) => R z t v *
      (f (X z t v, Y z t v) - f (X' z t v, Y z t v))
    (∀ z ∈ S, ∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ z ∈ S, ∀ t : ℝ≥0, 0 < t → Integrable (g z t) μ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ t : ℝ, 0 < t → t < η → ∀ z ∈ S,
        |(∫ v, g z t.toNNReal v ∂μ) / t -
          fderiv ℝ f z (d z, (0 : TodaState n))| ≤ ε) := by
  classical
  intro Ω μ F p X X' Y R b d g
  obtain ⟨hpotential, hintegrable⟩ :=
    toda_row_lift_compact_correction_integrable n ψ hψ W hW f hf hfc S
  refine ⟨hpotential, hintegrable, ?_⟩
  intro ε hε
  -- Obtain all bounds uniformly before choosing a start.
  obtain ⟨C, hC, hCbound⟩ :=
    toda_row_lift_compact_weighted_test_bound n ψ hψ f hf.continuous hfc S hS
  obtain ⟨D, hD, hDbound⟩ :=
    toda_row_lift_compact_drift_test_bound n f (hf.of_le (by simp)) S hS
  obtain ⟨δ, hδ, hlocal⟩ :=
    toda_row_lift_compact_weighted_local_expansion n ψ hψ S hS f
      (hf.of_le (by simp)) (ε / 2) (half_pos hε)
  let E := fun (t : ℝ≥0) => {v : Ω | ∃ j : Fin (n + 2),
    δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
  have hE (t : ℝ≥0) : MeasurableSet (E t) := by
    change MeasurableSet {v : Ω | ∃ j : Fin (n + 2),
      δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply (ContinuousMap.continuous_restrict (Icc 0 t)).measurable.comp
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : Ω → _))
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω → _)))
  let Q := fun t : ℝ => (n + 2 : ℝ) * (4 * Real.exp (-(δ ^ 2) / (2 * t)))
  have htail : Tendsto (fun t : ℝ => (C + D) * (Q t / t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Q] using (row_lift_max_tail_div_time_tendsto n δ hδ).const_mul (C + D)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (C + D) * (Q t / t) < ε / 2 :=
    htail.eventually (eventually_lt_nhds (half_pos hε))
  have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 ∧ t < δ ∧
      (C + D) * (Q t / t) < ε / 2 := by
    filter_upwards [(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds, hsmall] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsmall')
  refine ⟨η, hη, ?_⟩
  intro t ht htη z hz
  have hs := hηbound (by simpa [Real.dist_eq, abs_of_pos ht] using htη) ht
  have ht1 : t.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.1.le
  have htt : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hq : μ.real (E t.toNNReal) ≤ Q t := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (row_lift_input_max_tail_le n W hW t.toNNReal (Real.toNNReal_pos.mpr ht) δ hδ)
    have hQ : 0 ≤ Q t := by dsimp [Q]; positivity
    change μ.real (E t.toNNReal) ≤ ENNReal.toReal (ENNReal.ofReal (Q (t.toNNReal : ℝ))) at he
    rw [htt, ENNReal.toReal_ofReal hQ] at he
    exact he
  have hgood : ∀ᵐ v ∂μ, v ∈ (E t.toNNReal)ᶜ →
      |g z t.toNNReal v - t * fderiv ℝ f z (d z, 0)| ≤ ε / 2 * t := by
    filter_upwards [row_lift_inputs_zero_ae n W hW] with v hv he
    have hm : ∀ j : Fin (n + 2),
        pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) ≤ δ :=
      fun j => (lt_of_not_ge (fun hj => he ⟨j, hj⟩)).le
    have hh := hlocal z hz t.toNNReal v.1 v.2 ht1 (by simpa [htt] using hs.2.1.le) hv.1 hv.2 hm
    simpa only [g, R, X, X', Y, F, p, d, b, htt] using hh
  have hbad (v : Ω) (_ : v ∈ E t.toNNReal) : |g z t.toNNReal v| ≤ C := by
    have hb := hCbound z hz _ (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.1.le
      (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.2
      (X z t.toNNReal v) (X' z t.toNNReal v) (Y z t.toNNReal v)
    simpa only [Real.norm_eq_abs] using hb
  have hc : |fderiv ℝ f z (d z, (0 : TodaState n))| ≤ D := by
    simpa only [Real.norm_eq_abs, d, b] using hDbound z hz
  have hb := toda_row_lift_integrated_local_error_bound μ (E t.toNNReal) (hE _)
    (g z t.toNNReal) (hintegrable z hz _ (Real.toNNReal_pos.mpr ht))
    t (ε / 2) C D (Q t) (fderiv ℝ f z (d z, 0)) ht.le (half_pos hε).le hC hD hc hq hgood hbad
  have hQ : 0 ≤ Q t := by dsimp [Q]; positivity
  have htd : (C + t * D) * Q t ≤ (C + D) * Q t :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hs.1.le hD]) hQ
  have htail' : (C + D) * Q t < ε / 2 * t := by
    have hh := hs.2.2
    rw [← mul_div_assoc, div_lt_iff₀ ht] at hh
    exact hh
  have hb' : |(∫ v, g z t.toNNReal v ∂μ) - t * fderiv ℝ f z (d z, 0)| ≤ ε * t := by
    linarith
  rw [← show t * fderiv ℝ f z (d z, 0) / t = fderiv ℝ f z (d z, 0) by field_simp,
    ← sub_div, abs_div, abs_of_pos ht]
  exact (div_le_iff₀ ht).2 hb'

end PathLaws.Polymer.OCY
