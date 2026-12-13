module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactAffine
public import PathLaws.Polymer.OCY.TodaRowLiftCompactStochastic
public import PathLaws.Polymer.OCY.TodaRowLiftCompactIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- The literal affine killing correction is integrable, using the compact
weighted bound and `row_lift_killing_factor_le_one`, for step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_killing_integrable (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let H := fun (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + a.1 i t : TodaState n))
    let k := fun (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))))
    Integrable (fun a => (k a - 1) * (ψ (H a).2 * f (H a))) μ := by
  intro μ H k
  have hH : Continuous H := by
    apply Continuous.prodMk
    · apply Continuous.add continuous_const
      apply continuous_pi
      intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          exact
          (continuous_eval_const t).comp (continuous_snd : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.2))
      | cast i =>
          simp only [Fin.snoc_castSucc]
          exact
          (continuous_eval_const t).comp ((continuous_apply i).comp (continuous_fst : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.1)))
    · apply continuous_pi
      intro i
      exact continuous_const.add ((continuous_eval_const t).comp
        ((continuous_apply i).comp continuous_fst))
  have hk : Continuous k := by
    apply Continuous.rexp
    apply Continuous.neg
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 (t : ℝ)
    apply continuous_finsetSum
    intro i _
    exact (((continuous_const.add (continuous_eval.comp
      (((continuous_apply i.succ).comp continuous_fst.fst).prodMk
        (continuous_real_toNNReal.comp continuous_snd)))).sub
      (continuous_const.add (continuous_eval.comp
        (((continuous_apply i.castSucc).comp continuous_fst.fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))))).rexp)
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ
    (whittaker_values_ground_state n ψ hψ).1.continuous f hfc
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg (f (0, 0))).trans (hB _)
  have hbound (a : InputPaths n × C(ℝ≥0, ℝ)) :
      ‖(k a - 1) * (ψ (H a).2 * f (H a))‖ ≤ D * B := by
    by_cases hz : f (H a) = 0
    · simp only [hz, mul_zero, norm_zero]
      exact mul_nonneg hD₀ hB₀
    have hk₀ := (row_lift_killing_factor_le_one n t z.2 a.1).2.1.le
    have hk₁ := (row_lift_killing_factor_le_one n t z.2 a.1).2.2
    have hka : ‖k a - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> dsimp [k] at * <;> linarith
    rw [norm_mul, norm_mul]
    have hb := mul_le_mul (mul_le_mul hka (hD (H a).1 (H a).2 hz)
      (norm_nonneg _) (by positivity)) (hB (H a)) (norm_nonneg (f (H a)))
      (by positivity : 0 ≤ (1 : ℝ) * D)
    simpa only [one_mul, mul_assoc] using hb
  apply (integrable_const (D * B)).mono'
  · exact ((hk.sub continuous_const).mul
      (((whittaker_values_ground_state n ψ hψ).1.continuous.comp
        (continuous_snd.comp hH)).mul (hf.continuous.comp hH))).aestronglyMeasurable
  · exact ae_of_all _ hbound

/-- The discarded affine killing correction has one bound for every start;
`row_lift_input_max_tail_le` and `row_lift_max_tail_div_time_tendsto` give the
Gaussian tail needed in step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_killing_discarded_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let H := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + a.1 i t : TodaState n))
    let k := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))))
    let E := fun (t : ℝ≥0) (a : ℝ) => {v : Ω | ∃ j : Fin (n + 2),
      a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t → ∀ (a : ℝ), 0 < a →
      ∀ z : TodaState (n + 1) × TodaState n,
        IntegrableOn (fun v => (k t z v - 1) * (ψ (H t z v).2 * f (H t z v))) (E t a) μ ∧
        ‖∫ v in E t a, (k t z v - 1) * (ψ (H t z v).2 * f (H t z v)) ∂μ‖ ≤
          C * ((n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ))))) := by
  intro Ω μ H k E
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ
    (whittaker_values_ground_state n ψ hψ).1.continuous f hfc
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg (f (0, 0))).trans (hB _)
  refine ⟨D * B, mul_nonneg hD₀ hB₀, ?_⟩
  intro t ht a ha z
  refine ⟨(toda_row_lift_affine_killing_integrable n ψ hψ W f hf hfc t z).integrableOn, ?_⟩
  have hbound (v : Ω) : ‖(k t z v - 1) * (ψ (H t z v).2 * f (H t z v))‖ ≤ D * B := by
    by_cases hz : f (H t z v) = 0
    · simp only [hz, mul_zero, norm_zero]
      exact mul_nonneg hD₀ hB₀
    have hk₀ := (row_lift_killing_factor_le_one n t z.2 v.1).2.1.le
    have hk₁ := (row_lift_killing_factor_le_one n t z.2 v.1).2.2
    have hka : ‖k t z v - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> dsimp [k] at * <;> linarith
    rw [norm_mul, norm_mul]
    have hb := mul_le_mul (mul_le_mul hka (hD (H t z v).1 (H t z v).2 hz)
      (norm_nonneg _) (by positivity)) (hB (H t z v)) (norm_nonneg (f (H t z v)))
      (by positivity : 0 ≤ (1 : ℝ) * D)
    simpa only [one_mul, mul_assoc] using hb
  have htail : μ.real (E t a) ≤
      (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (row_lift_input_max_tail_le n W hW t ht a ha)
    have hn : 0 ≤ (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by positivity
    rw [ENNReal.toReal_ofReal hn] at he
    exact he
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun v _ => hbound v)).trans
    (mul_le_mul_of_nonneg_left htail (mul_nonneg hD₀ hB₀))

private theorem compact_increment_uniform {A : Type*} [NormedAddCommGroup A]
    (F : A → ℝ) (hF : Continuous F) (S : Set A) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ d : A, ‖d‖ < δ → |F (x + d) - F x| < ε := by
  let V : Set (A × A) := {p | |F (p.1 + p.2) - F p.1| < ε}
  have hV : IsOpen V := isOpen_lt
    (((hF.comp (continuous_fst.add continuous_snd)).sub (hF.comp continuous_fst)).abs)
    continuous_const
  have htube : V ∈ (𝓝ˢ S) ×ˢ 𝓝 (0 : A) :=
    hS.mem_nhdsSet_prod_of_forall (fun x hx => by
      rw [← nhds_prod_eq]
      apply hV.mem_nhds
      change |F (x + 0) - F x| < ε
      simpa only [add_zero, sub_self, abs_zero] using hε)
  obtain ⟨T, hT, U, hU, hTU⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, ?_⟩
  intro x hx d hd
  change (x, d) ∈ V
  apply hTU ⟨subset_of_mem_nhdsSet hT hx, ?_⟩
  apply hδU
  simpa only [Metric.mem_ball, dist_zero_right] using hd

/-- On a compact set, the Toda potential and the weighted compact test vary
uniformly under small increments, as required for step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. The weighted-test
continuity follows from `whittaker_values_ground_state`. -/
theorem toda_row_lift_affine_killing_compact_continuity (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : Continuous f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ d : TodaState (n + 1) × TodaState n,
      ‖d‖ < δ →
      |(∑ i : Fin n, Real.exp ((z.2 + d.2) i.succ - (z.2 + d.2) i.castSucc)) -
        (∑ i : Fin n, Real.exp (z.2 i.succ - z.2 i.castSucc))| < ε ∧
      |ψ (z.2 + d.2) * f (z + d) - ψ z.2 * f z| < ε := by
  let V : TodaState (n + 1) × TodaState n → ℝ := fun z =>
    ∑ i : Fin n, Real.exp (z.2 i.succ - z.2 i.castSucc)
  let G : TodaState (n + 1) × TodaState n → ℝ := fun z => ψ z.2 * f z
  have hV : Continuous V := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i.succ).comp continuous_snd).sub
      ((continuous_apply i.castSucc).comp continuous_snd)).rexp
  have hG : Continuous G := ((whittaker_values_ground_state n ψ hψ).1.continuous.comp
    continuous_snd).mul hf
  obtain ⟨δ₁, hδ₁, h₁⟩ := compact_increment_uniform V hV S hS ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := compact_increment_uniform G hG S hS ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro z hz d hd
  exact ⟨h₁ z hz d (hd.trans_le (min_le_left _ _)),
    h₂ z hz d (hd.trans_le (min_le_right _ _))⟩

/-- Small lower-path maxima uniformly control the averaged Toda potential,
with its interval-integrability certificate, using
`row_lift_killing_factor_le_one` and compact continuity as in step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_killing_potential_average (n : ℕ)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ (t : ℝ≥0) (v : InputPaths n),
      (∀ i, pathAbsMax t (v i) ≤ δ) →
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
      |(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal))) -
        (t : ℝ) * (∑ i : Fin n, Real.exp (z.2 i.succ - z.2 i.castSucc))| ≤
          ε * (t : ℝ) := by
  let V : TodaState n → ℝ := fun y => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
  have hV : Continuous V := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i.succ).sub (continuous_apply i.castSucc)).rexp
  obtain ⟨ρ, hρ, hρbound⟩ := compact_increment_uniform V hV
    (Prod.snd '' S) (hS.image continuous_snd) ε hε
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro z hz t v hv
  have hi := (row_lift_killing_factor_le_one n t z.2 v).1
  refine ⟨hi, ?_⟩
  let F : ℝ → ℝ := fun r => V (z.2 + fun i => v i r.toNNReal)
  have hF : IntervalIntegrable F volume 0 (t : ℝ) := hi
  have hpoint (r : ℝ) (hr : r ∈ uIoc (0 : ℝ) (t : ℝ)) :
      ‖F r - V z.2‖ ≤ ε := by
    have hr' : r ∈ Ioc (0 : ℝ) (t : ℝ) := (uIoc_of_le t.coe_nonneg) ▸ hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr'.2
    have hd : ‖(fun i => v i r.toNNReal : TodaState n)‖ < ρ := by
      have hb : ‖(fun i => v i r.toNNReal : TodaState n)‖ ≤ ρ / 2 := by
        apply (pi_norm_le_iff_of_nonneg (half_pos hρ).le).2
        intro i
        exact (pathAbsMax_le_iff_provider t (v i) (ρ / 2)).1 (hv i) _ hrt
      exact hb.trans_lt (half_lt_self hρ)
    exact (hρbound z.2 ⟨z, hz, rfl⟩ _ hd).le
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have heq : (∫ r : ℝ in 0..(t : ℝ), F r - V z.2) =
      (∫ r : ℝ in 0..(t : ℝ), F r) - (t : ℝ) * V z.2 := by
    rw [intervalIntegral.integral_sub hF intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
  rw [heq, Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hb
  simpa only [F, V, Pi.add_apply, mul_comm] using hb

private theorem killing_local_algebra (J t V g₀ g₁ : ℝ) (hJ : |J| ≤ 1) :
    |(Real.exp (-J) - 1) * g₁ + t * V * g₀| ≤
      J ^ 2 * |g₁| + |J| * |g₁ - g₀| + |J - t * V| * |g₀| := by
  have hexp : |Real.exp (-J) - 1 + J| ≤ J ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -J) (by simpa only [abs_neg] using hJ)
    simpa only [sub_neg_eq_add, neg_sq] using h
  have h₁ : |(Real.exp (-J) - 1 + J) * g₁| ≤ J ^ 2 * |g₁| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  calc
    |(Real.exp (-J) - 1) * g₁ + t * V * g₀| =
        |(Real.exp (-J) - 1 + J) * g₁ - J * (g₁ - g₀) - (J - t * V) * g₀| := by
          congr 1
          ring
    _ ≤ |(Real.exp (-J) - 1 + J) * g₁| + |J * (g₁ - g₀)| +
        |(J - t * V) * g₀| := by
      have h := abs_sub ((Real.exp (-J) - 1 + J) * g₁ - J * (g₁ - g₀)) ((J - t * V) * g₀)
      have h' := abs_sub ((Real.exp (-J) - 1 + J) * g₁) (J * (g₁ - g₀))
      linarith
    _ ≤ J ^ 2 * |g₁| + |J| * |g₁ - g₀| + |J - t * V| * |g₀| := by
      rw [abs_mul, abs_mul, abs_mul]
      rw [abs_mul] at h₁
      linarith

/-- The actual affine killing correction has a uniform small-path remainder.
This is the good-event estimate in step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`, using
`toda_row_lift_affine_killing_potential_average`,
`toda_row_lift_affine_killing_compact_continuity`, and the compact weighted
bound from `row_lift_lower_support_bound`. -/
theorem toda_row_lift_affine_killing_local_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let H := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + a.1 i t : TodaState n))
    let V := fun y : TodaState n => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
    let J := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) (a : Ω) =>
      ∫ r : ℝ in 0..(t : ℝ), V (fun i => z.2 i + a.1 i r.toNNReal)
    let g := fun p : TodaState (n + 1) × TodaState n => ψ p.2 * f p
    ∃ B M : ℝ, 0 ≤ B ∧ 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ (t : ℝ≥0) (a : Ω),
        (t : ℝ) * M ≤ 1 →
        (∀ j : Fin (n + 2), pathAbsMax t
          (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j) ≤ δ) →
        IntervalIntegrable (fun r : ℝ => V (fun i => z.2 i + a.1 i r.toNNReal))
          volume 0 (t : ℝ) ∧
        |(Real.exp (-J t z a) - 1) * g (H t z a) +
            (t : ℝ) * V z.2 * g z| ≤
          (M ^ 2 * B * (t : ℝ) + ε * (M + B)) * (t : ℝ) := by
  intro Ω H V J g
  -- The compact test is globally bounded; the starting potential is compactly bounded.
  have hg : Continuous g := ((whittaker_values_ground_state n ψ hψ).1.continuous.comp
    continuous_snd).mul hf.continuous
  obtain ⟨B, hB⟩ := (hfc.mul_left : HasCompactSupport g).exists_bound_of_continuous hg
  have hB₀ : 0 ≤ B := (norm_nonneg (g (0, 0))).trans (hB _)
  have hV : Continuous (fun z : TodaState (n + 1) × TodaState n => V z.2) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i.succ).comp continuous_snd).sub
      ((continuous_apply i.castSucc).comp continuous_snd)).rexp
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hV.continuousOn
  let M := max C 0 + 1
  have hM : 1 ≤ M := by dsimp [M]; exact le_add_of_nonneg_left (le_max_right C 0)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨B, M, hB₀, hM, ?_⟩
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := toda_row_lift_affine_killing_potential_average n S hS
    (min ε 1) (lt_min hε zero_lt_one)
  obtain ⟨δ₂, hδ₂, h₂⟩ := toda_row_lift_affine_killing_compact_continuity n ψ hψ
    f hf.continuous S hS ε hε
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), ?_⟩
  intro z hz t a ht ha
  have hlow (i : Fin (n + 1)) : pathAbsMax t (a.1 i) ≤ δ₁ := by
    have hh := (ha i.castSucc).trans (min_le_left δ₁ (δ₂ / 2))
    simpa only [Fin.snoc_castSucc, Real.norm_eq_abs] using hh
  obtain ⟨hi, hav⟩ := h₁ z hz t a.1 hlow
  change IntervalIntegrable _ volume 0 (t : ℝ) at hi
  have hav' : |J t z a - (t : ℝ) * V z.2| ≤ min ε 1 * (t : ℝ) := hav
  have hJ : |J t z a| ≤ (t : ℝ) * M := by
    have hb : |V z.2| ≤ C := hC z hz
    calc
      _ ≤ |J t z a - (t : ℝ) * V z.2| + |(t : ℝ) * V z.2| :=
        by
          simpa only [sub_add_cancel] using
            (abs_add_le (J t z a - (t : ℝ) * V z.2) ((t : ℝ) * V z.2))
      _ ≤ min ε 1 * (t : ℝ) + (t : ℝ) * C := by
        rw [abs_mul, abs_of_nonneg t.coe_nonneg]
        exact add_le_add hav' (mul_le_mul_of_nonneg_left hb t.coe_nonneg)
      _ ≤ (t : ℝ) * M := by
        have he := min_le_right ε (1 : ℝ)
        have hc := le_max_left C (0 : ℝ)
        dsimp [M]
        nlinarith [t.coe_nonneg]
  -- The shared lower increments and the independent last scalar stay in one tube.
  let d : TodaState (n + 1) × TodaState n :=
    ((Fin.snoc (fun i => a.1 i t) (a.2 t)), fun i => a.1 i t)
  have hd : ‖d‖ < δ₂ := by
    have he (j : Fin (n + 2)) :
        ‖(Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)) j‖ ≤ δ₂ / 2 := by
      have hb := (ha j).trans (min_le_right δ₁ (δ₂ / 2))
      have hh := (pathAbsMax_le_iff_provider t
        (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j) (δ₂ / 2)).1 hb t le_rfl
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Real.norm_eq_abs] using hh
      | cast i => simpa only [Fin.snoc_castSucc, Real.norm_eq_abs] using hh
    have hu := (pi_norm_le_iff_of_nonneg (half_pos hδ₂).le).2 he
    have hl : ‖(fun i => a.1 i t : TodaState n)‖ ≤ δ₂ / 2 := by
      apply (pi_norm_le_iff_of_nonneg (half_pos hδ₂).le).2
      intro i
      simpa only [Fin.snoc_castSucc] using he i.castSucc
    exact (max_le hu hl).trans_lt (half_lt_self hδ₂)
  have hgclose : |g (H t z a) - g z| ≤ ε := (h₂ z hz d hd).2.le
  -- The exponential remainder is quadratic in the integrated potential.
  have hb := killing_local_algebra (J t z a) (t : ℝ) (V z.2) (g z)
    (g (H t z a)) (hJ.trans ht)
  have hsq : J t z a ^ 2 ≤ ((t : ℝ) * M) ^ 2 := by
    nlinarith [sq_abs (J t z a), abs_nonneg (J t z a), t.coe_nonneg]
  have hjε : |J t z a - (t : ℝ) * V z.2| ≤ ε * (t : ℝ) :=
    hav'.trans (mul_le_mul_of_nonneg_right (min_le_left ε 1) t.coe_nonneg)
  refine ⟨hi, hb.trans ?_⟩
  calc
    _ ≤ ((t : ℝ) * M) ^ 2 * B + ((t : ℝ) * M) * ε + (ε * (t : ℝ)) * B := by
      exact add_le_add (add_le_add
        (mul_le_mul hsq (hB _) (abs_nonneg _) (sq_nonneg _))
        (mul_le_mul hJ hgclose (abs_nonneg _) (mul_nonneg t.coe_nonneg hM₀)))
        (mul_le_mul hjε (hB _) (abs_nonneg _) (mul_nonneg hε.le t.coe_nonneg))
    _ = (M ^ 2 * B * (t : ℝ) + ε * (M + B)) * (t : ℝ) := by ring

/-- The literal Feynman--Kac killing correction converges uniformly on compact
start sets. This proves step 2 of
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`, using
`toda_row_lift_affine_killing_local_bound`, `row_lift_input_max_tail_le`,
`row_lift_max_tail_div_time_tendsto`, and
`toda_row_lift_integrated_local_error_bound`. -/
theorem toda_row_lift_compact_affine_killing_tendsto (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let H := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
        (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + a.1 i t : TodaState n))
    let V := fun y : TodaState n => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
    let J := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
        (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ∫ r : ℝ in 0..(t : ℝ), V (fun i => z.2 i + a.1 i r.toNNReal)
    let k := fun t z a => Real.exp (-J t z a)
    let g := fun p : TodaState (n + 1) × TodaState n => ψ p.2 * f p
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∀ z ∈ S, |(∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / t -
        (-V z.2 * g z)| ≤ ε := by
  intro μ H V J k g ε hε
  let Ω := InputPaths n × C(ℝ≥0, ℝ)
  let F := fun (t : ℝ≥0) z (a : Ω) => (k t z a - 1) * g (H t z a)
  let c := fun z : TodaState (n + 1) × TodaState n => -V z.2 * g z
  have hg : Continuous g := ((whittaker_values_ground_state n ψ hψ).1.continuous.comp
    continuous_snd).mul hf.continuous
  obtain ⟨C, hCb⟩ := (hfc.mul_left : HasCompactSupport g).exists_bound_of_continuous hg
  have hC : 0 ≤ C := (norm_nonneg (g (0, 0))).trans (hCb _)
  have hc : Continuous c := by
    apply Continuous.mul _ hg
    apply Continuous.neg
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i.succ).comp continuous_snd).sub
      ((continuous_apply i.castSucc).comp continuous_snd)).rexp
  obtain ⟨D₀, hD₀⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hDb (z) (hz : z ∈ S) : |c z| ≤ D := (hD₀ z hz).trans (le_max_left _ _)
  obtain ⟨B, M, hB, hM, hlocal⟩ :=
    toda_row_lift_affine_killing_local_bound n ψ hψ f hf hfc S hS
  let α := ε / (4 * (M + B + 1))
  have hden : 0 < 4 * (M + B + 1) := by positivity
  have hα : 0 < α := div_pos hε hden
  have hαeq : α * (4 * (M + B + 1)) = ε := div_mul_cancel₀ _ hden.ne'
  have hαsmall : α * (M + B) < ε / 2 := by nlinarith
  obtain ⟨δ, hδ, hb⟩ := hlocal α hα
  let E := fun (t : ℝ≥0) => {a : Ω | ∃ j : Fin (n + 2),
    δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j)}
  have hE (t : ℝ≥0) : MeasurableSet (E t) := by
    change MeasurableSet {a : Ω | ∃ j : Fin (n + 2),
      δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j)}
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply (ContinuousMap.continuous_restrict (Icc 0 t)).measurable.comp
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (measurable_snd : Measurable (Prod.snd : Ω → _))
    | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using
        ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω → _)))
  let Q := fun t : ℝ => (n + 2 : ℝ) * (4 * Real.exp (-(δ ^ 2) / (2 * t)))
  -- Choose the good-event and discarded-tail time bounds before the start.
  have hcoef : Tendsto (fun t : ℝ => M ^ 2 * B * t + α * (M + B))
      (𝓝[>] 0) (𝓝 (α * (M + B))) := by
    simpa only [id_eq, mul_zero, zero_add] using
      ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add
        tendsto_const_nhds : Tendsto (fun t : ℝ => M ^ 2 * B * t + α * (M + B))
          (𝓝[>] 0) (𝓝 (M ^ 2 * B * 0 + α * (M + B))))
  have htime : Tendsto (fun t : ℝ => t * M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t)
        (𝓝[>] 0) (𝓝 0)).mul_const M)
  have htail : Tendsto (fun t : ℝ => (C + D) * (Q t / t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Q] using
      (row_lift_max_tail_div_time_tendsto n δ hδ).const_mul (C + D)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 ∧ t * M < 1 ∧
      M ^ 2 * B * t + α * (M + B) < ε / 2 ∧ (C + D) * (Q t / t) < ε / 2 := by
    filter_upwards [(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      htime.eventually (eventually_lt_nhds zero_lt_one),
      hcoef.eventually (eventually_lt_nhds hαsmall),
      htail.eventually (eventually_lt_nhds (half_pos hε))] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hs)
  refine ⟨η, hη, ?_⟩
  intro t ht htη z hz
  have hs' := hηb (by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htη) ht
  have htt : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hq : μ.real (E t.toNNReal) ≤ Q t := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (row_lift_input_max_tail_le n W hW t.toNNReal (Real.toNNReal_pos.mpr ht) δ hδ)
    change μ.real (E t.toNNReal) ≤ ENNReal.toReal (ENNReal.ofReal (Q (t.toNNReal : ℝ))) at he
    have hQ : 0 ≤ Q t := by dsimp [Q]; positivity
    rwa [htt, ENNReal.toReal_ofReal hQ] at he
  have hgood : ∀ᵐ a ∂μ, a ∈ (E t.toNNReal)ᶜ →
      |F t.toNNReal z a - t * c z| ≤ ε / 2 * t := by
    apply ae_of_all
    intro a ha
    have hm : ∀ j : Fin (n + 2), pathAbsMax t.toNNReal
        (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j) ≤ δ :=
      fun j => (lt_of_not_ge (fun hj => ha ⟨j, hj⟩)).le
    have hh := (hb z hz t.toNNReal a (by simpa only [htt] using hs'.2.1.le) hm).2
    change |F t.toNNReal z a + (t.toNNReal : ℝ) * V z.2 * g z| ≤ _ at hh
    rw [htt] at hh
    have he : F t.toNNReal z a - t * c z = F t.toNNReal z a + t * V z.2 * g z := by
      dsimp [c]; ring
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hs'.2.2.1.le ht.le)
  have hbad (a : Ω) (_ : a ∈ E t.toNNReal) : |F t.toNNReal z a| ≤ C := by
    have hk := (row_lift_killing_factor_le_one n t.toNNReal z.2 a.1).2
    change 0 < k t.toNNReal z a ∧ k t.toNNReal z a ≤ 1 at hk
    have hk' : |k t.toNNReal z a - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hk.1.le, hk.2]
    change |(k t.toNNReal z a - 1) * g (H t.toNNReal z a)| ≤ C
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)).trans
      (by simpa only [one_mul, Real.norm_eq_abs, Pi.mul_apply, g] using hCb (H t.toNNReal z a))
  have hi : Integrable (F t.toNNReal z) μ :=
    toda_row_lift_affine_killing_integrable n ψ hψ W f hf hfc t.toNNReal z
  have hierr := toda_row_lift_integrated_local_error_bound μ (E t.toNNReal) (hE _)
    (F t.toNNReal z) hi t (ε / 2) C D (Q t) (c z)
    ht.le (half_pos hε).le hC hD (hDb z hz) hq hgood hbad
  have hQ : 0 ≤ Q t := by dsimp [Q]; positivity
  have htd : (C + t * D) * Q t ≤ (C + D) * Q t :=
    mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_of_le_one_left hD hs'.1.le) C) hQ
  have htail' : (C + D) * Q t < ε / 2 * t := by
    have hh := hs'.2.2.2
    rw [← mul_div_assoc, div_lt_iff₀ ht] at hh
    exact hh
  have he : |(∫ a, F t.toNNReal z a ∂μ) - t * c z| ≤ ε * t := by linarith
  change |(∫ a, F t.toNNReal z a ∂μ) / t - c z| ≤ ε
  rw [← show t * c z / t = c z by field_simp, ← sub_div, abs_div, abs_of_pos ht]
  exact (div_le_iff₀ ht).2 he

end PathLaws.Polymer.OCY
