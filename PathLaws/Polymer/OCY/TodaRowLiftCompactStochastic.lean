module

public import PathLaws.Polymer.OCY.TodaRowLiftStochasticDrift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- The Whittaker denominator has a positive lower bound on a compact set of
joint starts, by `whittaker_values_ground_state` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_whittaker_lower_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, c ≤ ψ z.2 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne
      ((whittaker_values_ground_state n ψ hψ).1.continuous.comp continuous_snd).continuousOn
    exact ⟨ψ z.2, (hψ z.2).2.1, fun y hy => hmin hy⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

/-- Uniform weighted compact-test bound from `row_lift_lower_support_bound`
and `toda_row_lift_compact_whittaker_lower_bound` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_weighted_test_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ (k : ℝ), 0 ≤ k → k ≤ 1 → ∀ x x' y,
      ‖(k * ψ y / ψ z.2) * (f (x, y) - f (x', y))‖ ≤ C := by
  obtain ⟨c, hc, hcS⟩ := toda_row_lift_compact_whittaker_lower_bound n ψ hψ S hS
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hB₀ : 0 ≤ B := (norm_nonneg (f (0, 0))).trans (hB (0, 0))
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ
    (whittaker_values_ground_state n ψ hψ).1.continuous f hfc
  refine ⟨(D / c) * (B + B), mul_nonneg (div_nonneg hD₀ hc.le)
    (add_nonneg hB₀ hB₀), ?_⟩
  intro z hz k hk hk₁ x x' y
  by_cases hzero : f (x, y) = 0 ∧ f (x', y) = 0
  · rw [hzero.1, hzero.2, sub_self, mul_zero, norm_zero]
    exact mul_nonneg (div_nonneg hD₀ hc.le) (add_nonneg hB₀ hB₀)
  have hDy : ‖ψ y‖ ≤ D := by
    by_cases hx : f (x, y) = 0
    · exact hD x' y fun hx' => hzero ⟨hx, hx'⟩
    · exact hD x y hx
  have hfactor : ‖k * ψ y / ψ z.2‖ ≤ D / c := by
    rw [norm_div, norm_mul, Real.norm_eq_abs k, abs_of_nonneg hk,
      Real.norm_eq_abs (ψ z.2), abs_of_pos ((hψ z.2).2.1)]
    exact (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg (ψ y)) hk₁).trans hDy)
      ((hψ z.2).2.1.le)).trans (div_le_div_of_nonneg_left hD₀ hc (hcS z hz))
  rw [norm_mul]
  exact mul_le_mul hfactor ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
    (norm_nonneg _) (div_nonneg hD₀ hc.le)


/-- A single compact-start bound controls every discarded weighted test
integral, using `toda_row_lift_compact_weighted_test_bound` and
`row_lift_input_max_tail_le` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_discarded_test_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Y := fun (z : TodaState (n + 1) × TodaState n) (t : ℝ≥0) (v : Ω) =>
      (fun i => z.2 i + v.1 i t : TodaState n)
    let R := fun (z : TodaState (n + 1) × TodaState n) (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y z t v) / ψ z.2
    let E := fun (t : ℝ≥0) (a : ℝ) => {v : Ω | ∃ j : Fin (n + 2),
      a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ (t : ℝ≥0), 0 < t →
      ∀ (X X' : Ω → TodaState (n + 1)), Measurable X → Measurable X' →
      let g := fun v => R z t v * (f (X v, Y z t v) - f (X' v, Y z t v))
      Integrable g μ ∧ ∀ (a : ℝ), 0 < a →
        IntegrableOn g (E t a) μ ∧
        ‖∫ v in E t a, g v ∂μ‖ ≤
          C * ((n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ))))) := by
  intro Ω μ Y R E
  obtain ⟨C, hC, hb⟩ := toda_row_lift_compact_weighted_test_bound n ψ hψ f hf hfc S hS
  refine ⟨C, hC, ?_⟩
  intro z hz t ht X X' hX hX' g
  -- The pointwise result supplies integrability for the actual density.
  have hi := (row_lift_discarded_test_bound n ψ
    (whittaker_values_ground_state n ψ hψ).1.continuous z.2 (hψ z.2).2.1
    f hf hfc W hW).2
  obtain ⟨_, _, hi⟩ := hi
  have hg : Integrable g μ := (hi t ht X X' hX hX').1
  refine ⟨hg, fun a ha => ⟨hg.integrableOn, ?_⟩⟩
  -- Compact support gives a single bound, then the free Brownian tail applies.
  have hgb (v : Ω) : ‖g v‖ ≤ C :=
    hb z hz _ (row_lift_killing_factor_le_one n t z.2 v.1).2.1.le
      (row_lift_killing_factor_le_one n t z.2 v.1).2.2 (X v) (X' v) (Y z t v)
  have htail : μ.real (E t a) ≤
      (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (row_lift_input_max_tail_le n W hW t ht a ha)
    have hn : 0 ≤ (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by positivity
    rw [ENNReal.toReal_ofReal hn] at he
    exact he
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun v _ => hgb v)).trans
    (mul_le_mul_of_nonneg_left htail hC)


/-- Uniform stopped-input expansion from `toda_row_lift_compact_test_drift_expansion`
and `toda_row_lift_stopped_prefix` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_input_test_drift_expansion (n : ℕ)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S,
      let p := fun (t : ℝ≥0) (v : InputPaths n) =>
        (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
          (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
            (continuous_pi fun i => continuous_const.add
              ((v i).continuous.comp continuous_subtype_val))⟩ :
          C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
      ∀ (t : ℝ≥0) (v : InputPaths n) (w : C(ℝ≥0, ℝ)),
        t ≤ 1 → (t : ℝ) ≤ δ → (∀ i, v i 0 = 0) → w 0 = 0 →
        (∀ j : Fin (n + 2),
          pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v w j) ≤ δ) →
        |f (F t z.1 (p t v) (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩,
            fun i => z.2 i + v i t) -
          f (z.1 + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1)),
            fun i => z.2 i + v i t) -
          (t : ℝ) * fderiv ℝ f z (d, 0)| ≤ ε * (t : ℝ) := by
  intro F
  obtain ⟨δ, hδ, hbound⟩ :=
    toda_row_lift_compact_test_drift_expansion n S hS f hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz p b d t v w ht htδ hv hw hmax
  -- Stop each driver at the terminal time and apply the compact expansion.
  let a : C(Iic (1 : ℝ≥0), TodaState n) :=
    ⟨fun u => fun i => v i (min u.1 t), continuous_pi fun i =>
      (v i).continuous.comp (continuous_subtype_val.min continuous_const)⟩
  let c : C(Iic (1 : ℝ≥0), ℝ) :=
    ⟨fun u => w (min u.1 t) - w 0,
      (w.continuous.comp (continuous_subtype_val.min continuous_const)).sub continuous_const⟩
  have ha : ‖a‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hδ.le).2
    intro u
    apply (pi_norm_le_iff_of_nonneg hδ.le).2
    intro i
    exact (pathAbsMax_le_iff_provider t (v i) δ).1
      (by simpa only [Fin.snoc_castSucc] using hmax i.castSucc) _ (min_le_right _ _)
  have hc : ‖c‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hδ.le).2
    intro u
    change ‖w (min u.1 t) - w 0‖ ≤ δ
    rw [hw, sub_zero, Real.norm_eq_abs]
    exact (pathAbsMax_le_iff_provider t w δ).1
      (by simpa only [Fin.snoc_last] using hmax (Fin.last (n + 1))) _ (min_le_right _ _)
  have hb := hbound z hz a c ⟨t, ht⟩ ha hc htδ
  -- Identify the stopped lift with the lift on the actual horizon.
  have he := toda_row_lift_stopped_prefix n 1 t ht z.1 z.2 v w ⟨t, le_rfl⟩
  dsimp only at he
  have hp : (⟨fun u => WithLp.toLp 2 (z.2 + a u),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_const.add a.continuous)⟩ :
      C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1)))) =
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i (min u.1 t)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_subtype_val.min continuous_const)))⟩ :
        C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1)))) := rfl
  have hpt : (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i (min u.1 t)),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_pi fun i => continuous_const.add
          ((v i).continuous.comp (continuous_subtype_val.min continuous_const)))⟩ :
      C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))) = p t v := by
    apply ContinuousMap.ext
    intro u
    change WithLp.toLp 2 (fun i => z.2 i + v i (min u.1 t)) =
      WithLp.toLp 2 (fun i => z.2 i + v i u.1)
    rw [show min u.1 t = u.1 from min_eq_left u.2]
  rw [hpt] at he
  dsimp only at hb
  rw [hp, he] at hb
  have hD : (Fin.snoc (fun i => a ⟨t, ht⟩ i - a ⟨0, zero_le_one⟩ i)
      (c ⟨t, ht⟩ - c ⟨0, zero_le_one⟩) : TodaState (n + 1)) =
      Fin.snoc (fun i => v i t) (w t) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, c, ContinuousMap.coe_mk, min_self,
        min_eq_left (show (0 : ℝ≥0) ≤ t from bot_le), hw, sub_zero]
    | cast i => simp only [Fin.snoc_castSucc, a, ContinuousMap.coe_mk, min_self,
        min_eq_left (show (0 : ℝ≥0) ≤ t from bot_le), hv i, sub_zero]
  rw [hD] at hb
  simpa only [a, ContinuousMap.coe_mk, min_self, Pi.add_def, F, d, b] using hb

private theorem compact_stochastic_initial_drift_continuous (n : ℕ) :
    Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) -
        Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i))) := by
  have hb (i : Fin (n + 1)) : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      Real.exp (z.1 i.succ - z.2 i)) :=
    (((continuous_apply i.succ).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).rexp
  apply continuous_pi
  intro j
  have hs : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) j) := by
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (continuous_const : Continuous (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
    | cast i => simpa only [Fin.snoc_castSucc] using hb i
  have hc : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i)) : TodaState (n + 1)) j) := by
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (continuous_const : Continuous (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
    | succ i => simpa only [Fin.cons_succ] using hb i
  exact hs.sub hc

/-- The linear term in `toda_row_lift_compact_test_drift_expansion` is
bounded on compact sets (internal label `toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_drift_test_bound (n : ℕ)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 1 f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S,
      ‖fderiv ℝ f z
        ((Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) -
          Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i)),
          (0 : TodaState n))‖ ≤ C := by
  have hd := compact_stochastic_initial_drift_continuous n
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hc := hf'.clm_apply (hd.prodMk (continuous_const : Continuous (fun _ : TodaState (n + 1) × TodaState n => (0 : TodaState n))))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩


/-- The normalized density is jointly continuous in the lower start, time,
 and inputs, extending `row_lift_density_continuous` (internal label
 `toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_density_joint_continuous (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y)) :
    Continuous (fun q : TodaState n × (ℝ≥0 × InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(q.2.1 : ℝ), ∑ i : Fin n,
        Real.exp ((q.1 i.succ + q.2.2 i.succ r.toNNReal) -
          (q.1 i.castSucc + q.2.2 i.castSucc r.toNNReal)))) *
        ψ (fun i => q.1 i + q.2.2 i q.2.1) / ψ q.1) := by
  have hs := (whittaker_values_ground_state n ψ hψ).1.continuous
  have hi : Continuous (fun qr : (TodaState n × InputPaths n) × ℝ =>
      ∑ i : Fin n, Real.exp ((qr.1.1 i.succ + qr.1.2 i.succ qr.2.toNNReal) -
        (qr.1.1 i.castSucc + qr.1.2 i.castSucc qr.2.toNNReal))) := by
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hJ : Continuous (fun q : TodaState n × (ℝ≥0 × InputPaths n) =>
      ∫ r : ℝ in 0..(q.2.1 : ℝ), ∑ i : Fin n,
        Real.exp ((q.1 i.succ + q.2.2 i.succ r.toNNReal) -
          (q.1 i.castSucc + q.2.2 i.castSucc r.toNNReal))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · exact hi.comp ((continuous_fst.fst.prodMk continuous_fst.snd.snd).prodMk continuous_snd)
    · exact continuous_subtype_val.comp continuous_snd.fst
  have he : Continuous (fun q : TodaState n × (ℝ≥0 × InputPaths n) =>
      (fun i => q.1 i + q.2.2 i q.2.1 : TodaState n)) := by
    apply continuous_pi
    intro i
    fun_prop
  exact (hJ.neg.rexp.mul (hs.comp he)).div (hs.comp continuous_fst)
    (fun q => (hψ q.1).2.1.ne')




private theorem compact_uniform_neighborhood {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (D : A × B → ℝ) (hD : Continuous D) (K : Set A) (hK : IsCompact K)
    (q₀ : B) (hzero : ∀ y ∈ K, D (y, q₀) = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 q₀, ∀ y ∈ K, ∀ q ∈ U, |D (y, q) - 1| < ε := by
  let V : Set (A × B) := {p | |D p - 1| < ε}
  have hV : IsOpen V := isOpen_lt ((hD.sub continuous_const).abs) continuous_const
  have htube : V ∈ (𝓝ˢ K) ×ˢ 𝓝 q₀ :=
    hK.mem_nhdsSet_prod_of_forall (fun y hy => by
      rw [← nhds_prod_eq]
      apply hV.mem_nhds
      change |D (y, q₀) - 1| < ε
      simpa only [hzero y hy, sub_self, abs_zero] using hε)
  obtain ⟨A, hA, U, hU, hAU⟩ := Filter.mem_prod_iff.mp htube
  exact ⟨U, hU, fun y hy q hq => hAU ⟨subset_of_mem_nhdsSet hA hy, hq⟩⟩

/-- On compact lower starts the actual normalized density is close to one
in a common neighborhood of zero time and zero inputs, by
`toda_row_lift_density_joint_continuous` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_density_neighborhood (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (K : Set (TodaState n)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 ((0 : ℝ≥0), (0 : InputPaths n)), ∀ y ∈ K, ∀ q ∈ U,
      |Real.exp (-(∫ r : ℝ in 0..(q.1 : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + q.2 i.succ r.toNNReal) -
          (y i.castSucc + q.2 i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + q.2 i q.1) / ψ y - 1| < ε := by
  -- Separate the compact-neighborhood argument from the integral formula.
  apply compact_uniform_neighborhood _ (toda_row_lift_density_joint_continuous n ψ hψ)
    K hK ((0 : ℝ≥0), (0 : InputPaths n)) _ ε hε
  intro y _
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero, one_mul, Pi.zero_apply, ContinuousMap.zero_apply, add_zero,
    div_self (hψ y).2.1.ne']

/-- The density is uniformly close to one for small stopped driver maxima,
by `toda_row_lift_compact_density_neighborhood` and
`pathAbsMax_le_iff_provider` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_density_small_inputs (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (K : Set (TodaState n)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ (t : ℝ≥0) (v : InputPaths n),
      t ≤ 1 → (t : ℝ) ≤ δ → (∀ i, pathAbsMax t (v i) ≤ δ) →
      |Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y - 1| < ε := by
  let c : C(ℝ≥0, Iic (1 : ℝ≥0)) :=
    ⟨fun u => ⟨min u 1, min_le_right _ _⟩,
      (continuous_id.min continuous_const).subtype_mk _⟩
  let E : (Fin (n + 1) → C(Iic (1 : ℝ≥0), ℝ)) → InputPaths n :=
    fun a i => (a i).comp c
  have hE : Continuous E := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp c).comp (continuous_apply i)
  obtain ⟨U, hU, hbound⟩ :=
    toda_row_lift_compact_density_neighborhood n ψ hψ K hK ε hε
  have hzero : E 0 = 0 := by ext i u; rfl
  have hpre : {q : ℝ≥0 × (Fin (n + 1) → C(Iic (1 : ℝ≥0), ℝ)) |
      (q.1, E q.2) ∈ U} ∈ 𝓝 (0, 0) := by
    have hc : Continuous (fun q : ℝ≥0 × (Fin (n + 1) → C(Iic (1 : ℝ≥0), ℝ)) =>
        (q.1, E q.2)) := continuous_fst.prodMk (hE.comp continuous_snd)
    have hU' : U ∈ 𝓝 ((0 : ℝ≥0), E 0) := by rw [hzero]; exact hU
    exact hc.continuousAt.preimage_mem_nhds hU'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro y hy t v ht htδ hv
  -- Stop the input, then extend it constantly past the unit horizon.
  let a : Fin (n + 1) → C(Iic (1 : ℝ≥0), ℝ) := fun i =>
    ⟨fun u => v i (min u.1 t), (v i).continuous.comp
      (continuous_subtype_val.min continuous_const)⟩
  have ha : ‖a‖ ≤ r / 2 := by
    apply (pi_norm_le_iff_of_nonneg (half_pos hr).le).2
    intro i
    apply (ContinuousMap.norm_le _ (half_pos hr).le).2
    intro u
    exact (pathAbsMax_le_iff_provider t (v i) (r / 2)).1 (hv i)
      _ (min_le_right _ _)
  have hmem : (t, E a) ∈ U := by
    apply hball (a := (t, a))
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, NNReal.dist_eq,
      NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    exact (max_le htδ ha).trans_lt
      (half_lt_self hr)
  have he (i : Fin (n + 1)) (u : ℝ≥0) (hu : u ≤ t) : E a i u = v i u := by
    change v i (min (min u 1) t) = v i u
    rw [min_eq_left (hu.trans ht), min_eq_left hu]
  have hI : (∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + E a i.succ r.toNNReal) -
        (y i.castSucc + E a i.castSucc r.toNNReal))) =
      ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr
      ((uIcc_of_le t.coe_nonneg) ▸ hu).2
    simp only [he _ _ hu']
  have hb := hbound y hy (t, E a) hmem
  simpa only [hI, he _ t le_rfl] using hb


/-- Uniform weighted local expansion, combining
`toda_row_lift_compact_input_test_drift_expansion` with
`toda_row_lift_compact_density_small_inputs` (internal label
`toda-row-lift-compact-stochastic`). -/
theorem toda_row_lift_compact_weighted_local_expansion (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S,
      let p := fun (t : ℝ≥0) (v : InputPaths n) =>
        (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
          (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
            (continuous_pi fun i => continuous_const.add
              ((v i).continuous.comp continuous_subtype_val))⟩ :
          C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      let d := (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) -
        Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i))
      ∀ (t : ℝ≥0) (v : InputPaths n) (w : C(ℝ≥0, ℝ)),
        t ≤ 1 → (t : ℝ) ≤ δ → (∀ i, v i 0 = 0) → w 0 = 0 →
        (∀ j : Fin (n + 2),
          pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v w j) ≤ δ) →
        |(Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => z.2 i + v i t) / ψ z.2) *
          (f (F t z.1 (p t v) (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩,
              fun i => z.2 i + v i t) -
            f (z.1 + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1)),
              fun i => z.2 i + v i t)) -
          (t : ℝ) * fderiv ℝ f z (d, 0)| ≤ ε * (t : ℝ) := by
  intro F
  obtain ⟨C, hC, hCb⟩ := toda_row_lift_compact_drift_test_bound n f hf S hS
  have hpos : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    toda_row_lift_compact_input_test_drift_expansion n S hS f hf (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := toda_row_lift_compact_density_small_inputs n ψ hψ
    (Prod.snd '' S) (hS.image continuous_snd) (min 1 (ε / (2 * (C + 1))))
    (lt_min zero_lt_one hpos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro z hz p d t v w ht htδ hv hw hmax
  have hm₁ : ∀ j : Fin (n + 2),
      pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v w j) ≤ δ₁ :=
    fun j => (hmax j).trans (min_le_left _ _)
  have hm₂ (i : Fin (n + 1)) : pathAbsMax t (v i) ≤ δ₂ := by
    simpa only [Fin.snoc_castSucc] using (hmax i.castSucc).trans (min_le_right δ₁ δ₂)
  have he := h₁ z hz t v w ht (htδ.trans (min_le_left _ _)) hv hw hm₁
  have hr := h₂ z.2 ⟨z, hz, rfl⟩ t v ht (htδ.trans (min_le_right _ _)) hm₂
  have hc := hCb z hz
  change |fderiv ℝ f z (d, 0)| ≤ C at hc
  -- Split the weighted error into the expansion error and density error.
  let R := Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
      (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
    ψ (fun i => z.2 i + v i t) / ψ z.2
  let A := f (F t z.1 (p t v) (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩,
      fun i => z.2 i + v i t) -
    f (z.1 + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1)),
      fun i => z.2 i + v i t)
  let c := fderiv ℝ f z (d, 0)
  change |R - 1| < min 1 (ε / (2 * (C + 1))) at hr
  change |A - (t : ℝ) * c| ≤ ε / 4 * (t : ℝ) at he
  change |c| ≤ C at hc
  change |R * A - (t : ℝ) * c| ≤ ε * (t : ℝ)
  have hR : |R| ≤ 2 := by
    have := abs_sub_lt_iff.mp (hr.trans_le (min_le_left _ _))
    exact abs_le.mpr (by constructor <;> linarith)
  have hrc : |R - 1| ≤ ε / (2 * (C + 1)) :=
    (hr.trans_le (min_le_right _ _)).le
  have hprod : |R * (A - (t : ℝ) * c)| ≤ 2 * (ε / 4 * (t : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul hR he (abs_nonneg _) (by norm_num)
  have hprod₂ : |(R - 1) * ((t : ℝ) * c)| ≤
      (ε / (2 * (C + 1))) * ((t : ℝ) * C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul hrc (mul_le_mul_of_nonneg_left hc t.coe_nonneg)
      (mul_nonneg t.coe_nonneg (abs_nonneg c)) hpos.le
  have hratio : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    have hden : 0 < 2 * (C + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  calc
    |R * A - (t : ℝ) * c| = |R * (A - (t : ℝ) * c) + (R - 1) * ((t : ℝ) * c)| := by congr 1; ring
    _ ≤ |R * (A - (t : ℝ) * c)| + |(R - 1) * ((t : ℝ) * c)| := abs_add_le _ _
    _ ≤ 2 * (ε / 4 * (t : ℝ)) +
        (ε / (2 * (C + 1))) * ((t : ℝ) * C) := add_le_add hprod hprod₂
    _ ≤ ε * (t : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hratio t.coe_nonneg]

end PathLaws.Polymer.OCY
