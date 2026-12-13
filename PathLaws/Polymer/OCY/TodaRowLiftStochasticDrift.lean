module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactExpansion
public import PathLaws.Polymer.OCY.TodaRowLiftMaxTail
public import PathLaws.Polymer.OCY.TodaRowLiftDiffusion

@[expose] public section

/-! # Stochastic drift of the finite-start Toda row lift

The finite-start law is normalized by `toda_row_lift_shared_noise_generator`,
the terminal lift is continuous by `row_lift_input_terminal_continuous`, and
the local expansion comes from `toda_row_lift_compact_test_drift_expansion`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- Integrability of the finite-start row correction, using
`toda_row_lift_shared_noise_generator` and `row_lift_input_terminal_continuous`. -/
theorem toda_row_lift_stochastic_drift_integrable (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (z : TodaState (n + 1) × TodaState n)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let R := fun (t : ℝ≥0) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => z.2 i + v i t) / ψ z.2
    let M := fun t => ((brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t v))).prod W.toMeasure
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun (t : ℝ≥0) (v : Ω) =>
      (F t z.1 (p t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩,
        (fun i => z.2 i + v.1 i t))
    let H := fun (t : ℝ≥0) (v : Ω) =>
      (z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + v.1 i t))
    ∀ t : ℝ≥0, Integrable (fun v => f (X t v) - f (H t v)) (M t) := by
  classical
  intro Ω F R M p X H t
  obtain ⟨hprob, _⟩ := toda_row_lift_shared_noise_generator n ψ hψ W hW
  let : IsProbabilityMeasure ((brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t v))) := hprob t z.2
  have hX : Continuous (X t) := by
    apply (row_lift_input_terminal_continuous n t z).prodMk
    apply continuous_pi
    intro i
    exact continuous_const.add ((continuous_eval_const t).comp
      ((continuous_apply i).comp continuous_fst))
  have hH : Continuous (H t) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      apply continuous_const.add
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Function.comp_def] using
          (continuous_eval_const t).comp continuous_snd
      | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using
          (continuous_eval_const t).comp ((continuous_apply i).comp continuous_fst)
    · apply continuous_pi
      intro i
      exact continuous_const.add ((continuous_eval_const t).comp
        ((continuous_apply i).comp continuous_fst))
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hiX : Integrable (fun v => f (X t v)) (M t) :=
    (integrable_const C).mono' (hf.continuous.comp hX).aestronglyMeasurable
      (ae_of_all _ fun v => hC _)
  have hiH : Integrable (fun v => f (H t v)) (M t) :=
    (integrable_const C).mono' (hf.continuous.comp hH).aestronglyMeasurable
      (ae_of_all _ fun v => hC _)
  exact hiX.sub hiH


/-- The stopped-input version of `toda_row_lift_compact_test_drift_expansion`,
using `toda_row_lift_stopped_prefix` to identify the terminal row. -/
theorem toda_row_lift_input_test_drift_expansion (n : ℕ)
    (z : TodaState (n + 1) × TodaState n)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : ℝ≥0) (v : InputPaths n) (w : C(ℝ≥0, ℝ)),
        t ≤ 1 → (t : ℝ) ≤ δ → (∀ i, v i 0 = 0) → w 0 = 0 →
        (∀ j : Fin (n + 2),
          pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v w j) ≤ δ) →
        |f (F t z.1 (p t v) (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩,
            fun i => z.2 i + v i t) -
          f (z.1 + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1)),
            fun i => z.2 i + v i t) -
          (t : ℝ) * fderiv ℝ f z (d, 0)| ≤ ε * (t : ℝ) := by
  intro F p b d
  obtain ⟨δ, hδ, hbound⟩ :=
    toda_row_lift_compact_test_drift_expansion n {z} isCompact_singleton f hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t v w ht htδ hv hw hmax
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
  have hb := hbound z (by simp) a c ⟨t, ht⟩ ha hc htδ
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


/-- Weighted correction limit using `toda_row_lift_input_correction_bound`,
`toda_row_lift_compact_test_drift_expansion`, and
`row_lift_discarded_test_div_time_tendsto`. -/
theorem toda_row_lift_weighted_correction_tendsto (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (z : TodaState (n + 1) × TodaState n) (hψz : 0 < ψ z.2)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun (t : ℝ≥0) (v : Ω) =>
      F t z.1 (p t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩
    let X' := fun (t : ℝ≥0) (v : Ω) =>
      z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1))
    let Y := fun (t : ℝ≥0) (v : Ω) => ((fun i => z.2 i + v.1 i t) : TodaState n)
    let R := fun (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y t v) / ψ z.2
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
    let g := fun (t : ℝ≥0) (v : Ω) => R t v *
      (f (X t v, Y t v) - f (X' t v, Y t v))
    (∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ t : ℝ≥0, 0 < t → Integrable (g t) μ) ∧
    Tendsto (fun t : ℝ => (∫ v, g t.toNNReal v ∂μ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f z (d, (0 : TodaState n)))) := by
  classical
  intro Ω μ F p X X' Y R b d g
  have hX (t : ℝ≥0) : Measurable (X t) :=
    (row_lift_input_terminal_continuous n t z).measurable
  have hX' (t : ℝ≥0) : Measurable (X' t) := by
    apply Measurable.add measurable_const
    apply Measurable.of_eval
    intro j
    cases j using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last, Function.comp_def] using
        ((ContinuousMap.measurable_eval t).comp (measurable_snd : Measurable (Prod.snd : Ω → _)))
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using ((ContinuousMap.measurable_eval t).comp
        ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω → _))))
  -- Localize at a fixed maximum and bound the weighted difference there.
  obtain ⟨δ, hδ, C, hC, hcorr⟩ := toda_row_lift_input_correction_bound n z
  obtain ⟨D, hD, hdiff⟩ := row_lift_weighted_test_lipschitz_bound n ψ hψ z.2 hψz f hf hfc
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
  -- The compact support controls the Whittaker weight on the discarded tail.
  obtain ⟨hpotential, hi, htail⟩ := row_lift_discarded_test_div_time_tendsto n ψ hψ z.2 hψz
    f hf.continuous hfc W hW X X' hX hX' δ hδ
  change (∀ t : ℝ≥0, 0 < t → Integrable (g t) μ ∧ IntegrableOn (g t) (E t) μ) at hi
  refine ⟨hpotential, fun t ht => (hi t ht).1, ?_⟩
  let c := fderiv ℝ f z (d, (0 : TodaState n))
  let G := fun (t : ℝ) => (E t.toNNReal)ᶜ.indicator (fun v => g t.toNNReal v / t)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t.toNNReal ≤ 1 ∧ t ≤ δ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht ht₁ htδ
    exact ⟨ht, Real.toNNReal_le_iff_le_coe.mpr ht₁.le, htδ.le⟩
  have hpin := row_lift_inputs_zero_ae n W hW
  have hmeas : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (G t) μ := by
    filter_upwards [hsmall] with t ht
    exact (((hi t.toNNReal (Real.toNNReal_pos.mpr ht.1)).1.div_const t).aestronglyMeasurable).indicator
      (hE t.toNNReal).compl
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ v ∂μ, ‖G t v‖ ≤ D * C := by
    filter_upwards [hsmall] with t ht
    filter_upwards [hpin] with v hv
    by_cases he : v ∈ (E t.toNNReal)ᶜ
    · dsimp only [G]
      rw [indicator_of_mem he, norm_div, Real.norm_of_nonneg ht.1.le]
      have hmax : ∀ j : Fin (n + 2),
          pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) ≤ δ := by
        intro j
        exact (lt_of_not_ge (fun hj => he ⟨j, hj⟩)).le
      have hc := hcorr t.toNNReal v.1 v.2 ht.2.1
        (by simpa only [Real.coe_toNNReal t ht.1.le] using ht.2.2) hv.1 hv.2 hmax
      have hd := hdiff _ (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.1.le
        (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.2
        (X t.toNNReal v) (X' t.toNNReal v) (Y t.toNNReal v)
      change ‖g t.toNNReal v‖ ≤ D * ‖X t.toNNReal v - X' t.toNNReal v‖ at hd
      rw [Real.coe_toNNReal t ht.1.le] at hc
      exact (div_le_iff₀ ht.1).2 ((hd.trans (mul_le_mul_of_nonneg_left hc hD)).trans_eq
        (mul_assoc D C t).symm)
    · dsimp only [G]
      rw [indicator_of_notMem he, norm_zero]
      exact mul_nonneg hD hC
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun t : ℝ => G t v) (𝓝[>] 0) (𝓝 c) := by
    filter_upwards [hpin] with v hv
    have htest : Tendsto (fun t : ℝ =>
        (f (X t.toNNReal v, Y t.toNNReal v) -
          f (X' t.toNNReal v, Y t.toNNReal v)) / t) (𝓝[>] 0) (𝓝 c) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨ρ, hρ, hρbound⟩ := toda_row_lift_input_test_drift_expansion n z f
        (hf.of_le (by simp)) (ε / 2) (half_pos hε)
      have hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin (n + 2),
          pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) < ρ := by
        apply eventually_all.2
        intro j
        apply row_lift_path_max_eventually_small _ _ ρ hρ
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hv.2
        | cast i => simpa only [Fin.snoc_castSucc] using hv.1 i
      filter_upwards [hmax, self_mem_nhdsWithin,
        (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with t ht ht₀ ht₁ htρ
      have hb := hρbound t.toNNReal v.1 v.2
        (Real.toNNReal_le_iff_le_coe.mpr ht₁.le)
        (by simpa only [Real.coe_toNNReal t ht₀.le] using htρ.le)
        hv.1 hv.2 (fun j => (ht j).le)
      change |f (X t.toNNReal v, Y t.toNNReal v) -
        f (X' t.toNNReal v, Y t.toNNReal v) -
        (t.toNNReal : ℝ) * c| ≤ (ε / 2) * (t.toNNReal : ℝ) at hb
      rw [Real.coe_toNNReal t ht₀.le] at hb
      rw [Real.dist_eq, ← show t * c / t = c by field_simp [ht₀.ne'], ← sub_div, abs_div,
        abs_of_pos ht₀]
      exact ((div_le_iff₀ ht₀).2 hb).trans_lt (half_lt_self hε)
    have hR := ((row_lift_density_continuous n ψ hψ z.2).2.comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ≥0 => v)))).tendsto 0
    have hY₀ : Y 0 v = z.2 := by
      funext i
      exact (congrArg (fun r => z.2 i + r) (hv.1 i)).trans (add_zero _)
    change Tendsto (fun t : ℝ≥0 => R t v) (𝓝 0) (𝓝 (R 0 v)) at hR
    have hR₀ : R 0 v = 1 := by
      simp only [R, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
        Real.exp_zero, one_mul, hY₀, div_self hψz.ne']
    rw [hR₀] at hR
    have htime : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hRt := hR.comp htime
    have hproduct := hRt.mul htest
    simp only [one_mul] at hproduct
    apply hproduct.congr'
    have hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin (n + 2),
        pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) < δ := by
      apply eventually_all.2
      intro j
      apply row_lift_path_max_eventually_small _ _ δ hδ
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hv.2
      | cast i => simpa only [Fin.snoc_castSucc] using hv.1 i
    filter_upwards [hmax] with t ht
    have he : v ∈ (E t.toNNReal)ᶜ := fun ⟨j, hj⟩ => (ht j).not_ge hj
    dsimp only [G]
    rw [indicator_of_mem he]
    change R t.toNNReal v * (_ / t) = (R t.toNNReal v * _) / t
    exact (mul_div_assoc _ _ _).symm
  -- Pass the localized correction to the drift and restore the negligible tail.
  have hlocal := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω => D * C) hmeas hbound (integrable_const _) hlim
  have : IsProbabilityMeasure μ := inferInstance
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hlocal
  have hsum := htail.add hlocal
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hsmall] with t ht
  rw [show (∫ v, G t v ∂μ) =
      (∫ v in (E t.toNNReal)ᶜ, g t.toNNReal v ∂μ) / t by
        dsimp only [G]
        rw [integral_indicator (hE _).compl, integral_div], ← add_div,
    integral_add_compl (hE _) (hi t.toNNReal (Real.toNNReal_pos.mpr ht.1)).1]

/-- The finite-start stochastic drift from
`toda_row_lift_weighted_correction_tendsto` and the normalized density in
`toda_row_lift_shared_noise_generator`. -/
theorem toda_row_lift_stochastic_drift (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (z : TodaState (n + 1) × TodaState n)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let R := fun (t : ℝ≥0) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => z.2 i + v i t) / ψ z.2
    let M := fun t => ((brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t v))).prod W.toMeasure
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun (t : ℝ≥0) (v : Ω) =>
      (F t z.1 (p t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩,
        (fun i => z.2 i + v.1 i t))
    let H := fun (t : ℝ≥0) (v : Ω) =>
      (z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + v.1 i t))
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
    (∀ t : ℝ≥0, Integrable (fun v => f (X t v) - f (H t v)) (M t)) ∧
    Tendsto (fun t : ℝ =>
      (∫ v, (f (X t.toNNReal v) - f (H t.toNNReal v)) ∂M t.toNNReal) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f z (d, 0))) := by
  classical
  intro Ω F R M p X H b d
  refine ⟨toda_row_lift_stochastic_drift_integrable n ψ hψ W hW z f hf hfc, ?_⟩
  have hs := (whittaker_values_ground_state n ψ hψ).1.continuous
  have hp (y : TodaState n) : 0 < ψ y := (hψ y).2.1
  let μ := (brownianInputLaw n W).prod W.toMeasure
  have hR (t : ℝ≥0) : Measurable (fun v : Ω => R t v.1) := by
    exact ((row_lift_density_continuous n ψ hs z.2).2.comp
      (continuous_const.prodMk continuous_id)).measurable
  have hM (t : ℝ≥0) : M t = μ.withDensity
      (fun v : Ω => ENNReal.ofReal (R t v.1)) := by
    apply prod_withDensity_left
    exact ((hR t).comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : InputPaths n => (0 : C(ℝ≥0, ℝ)))))).ennreal_ofReal
  have hpos (t : ℝ≥0) (v : InputPaths n) : 0 ≤ R t v :=
    (div_pos (mul_pos (Real.exp_pos _) (hp _)) (hp _)).le
  have hI (t : ℝ≥0) :
      (∫ v, (f (X t v) - f (H t v)) ∂M t) =
        ∫ v : Ω, R t v.1 * (f (X t v) - f (H t v)) ∂μ := by
    rw [hM t, integral_withDensity_eq_integral_toReal_smul (hR t).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [ENNReal.toReal_ofReal (hpos t v.1), smul_eq_mul]
  have hlim := (toda_row_lift_weighted_correction_tendsto n ψ hs z (hp z.2)
    W hW f hf hfc).2.2
  apply hlim.congr'
  filter_upwards [] with t
  rw [hI]

end PathLaws.Polymer.OCY
