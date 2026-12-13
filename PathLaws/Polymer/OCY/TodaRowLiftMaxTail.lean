module

public import PathLaws.Polymer.OCY.EnsembleAux
public import PathLaws.Polymer.OCY.TodaRowLiftLocalization
public import PathLaws.Brownian.MaximalTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Maximum tails for the finite-start Toda drivers

The inputs in O'Connell, Section 8, consist of the lower Brownian row and
one independent scalar Brownian path. These estimates concern their original
product law, before the lower Doob density is applied.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8: the union bound and the Brownian maximum estimate
control all the free drivers of one row, including the scalar last driver. -/
theorem row_lift_input_max_tail_le (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) (ha : 0 < a) :
    ((brownianInputLaw n W).prod W.toMeasure)
        {v : InputPaths n × C(ℝ≥0, ℝ) |
          ∃ j : Fin (n + 2),
            a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)} ≤
      ENNReal.ofReal ((n + 2 : ℝ) *
        (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ))))) := by
  let μ := (brownianInputLaw n W).prod W.toMeasure
  let E := {w : C(ℝ≥0, ℝ) | a ≤ pathAbsMax t w}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const
      (ContinuousMap.continuous_restrict (Icc 0 t)).norm.measurable
  -- Every driver has the original scalar Brownian marginal.
  have hcoord (j : Fin (n + 2)) :
      MeasurePreserving (fun v : InputPaths n × C(ℝ≥0, ℝ) =>
        Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)
        μ W.toMeasure := by
    cases j using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last] using
        (measurePreserving_snd (μ := brownianInputLaw n W) (ν := W.toMeasure))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      change MeasurePreserving ((fun v : InputPaths n => v i) ∘ Prod.fst) μ W.toMeasure
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => W.toMeasure) i).comp
        (measurePreserving_fst (μ := brownianInputLaw n W) (ν := W.toMeasure))
  have htail (j : Fin (n + 2)) :
      μ {v | a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)} ≤
        ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by
    rw [show {v | a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)} =
      (fun v : InputPaths n × C(ℝ≥0, ℝ) =>
        Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) ⁻¹' E from rfl,
      (hcoord j).measure_preimage hE.nullMeasurableSet]
    exact brownian_abs_max_tail_le_provider W.toMeasure id hW t ht a ha
  -- Take the finite union over the lower inputs and the independent last input.
  calc
    _ = μ (⋃ j : Fin (n + 2),
        {v | a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}) := by
      congr 1
      ext v
      simp only [mem_ofPred_eq, mem_iUnion]
    _ ≤ ∑ j : Fin (n + 2),
        μ {v | a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)} :=
      measure_iUnion_fintype_le μ _
    _ ≤ ∑ _j : Fin (n + 2),
        ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) :=
      Finset.sum_le_sum fun j _ => htail j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (n + 2),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 2))]
      norm_cast

/-- O'Connell, Section 8: the finite union of input maximum tails, divided
by elapsed time, tends to zero. This also controls any fixed compact-support
bound multiplying that tail. -/
theorem row_lift_max_tail_div_time_tendsto (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ =>
      ((n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * t)))) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Gaussian exponential decay dominates the additional inverse time factor.
  have hb : 0 < a ^ 2 / 2 := div_pos (sq_pos_of_pos ha) (by norm_num)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a ^ 2 / 2) hb).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hc := h.const_mul ((n + 2 : ℝ) * 4)
  simp only [mul_zero] at hc
  convert hc using 1
  ext t
  simp only [Function.comp_apply, Real.rpow_one, div_eq_mul_inv, mul_inv_rev]
  ring_nf

/-- O'Connell, Section 8: Brownian pinning holds simultaneously for the
lower row and the independent scalar path under the original product law. -/
theorem row_lift_inputs_zero_ae (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    ∀ᵐ v : InputPaths n × C(ℝ≥0, ℝ)
      ∂(brownianInputLaw n W).prod W.toMeasure,
      (∀ i, v.1 i 0 = 0) ∧ v.2 0 = 0 := by
  have hrow : ∀ᵐ v ∂brownianInputLaw n W, ∀ i, v i 0 = 0 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin (n + 1) => W.toMeasure) i).quasiMeasurePreserving.ae
        hW.eval_zero_ae_eq_zero
  have hf := (measurePreserving_fst (μ := brownianInputLaw n W)
    (ν := W.toMeasure)).quasiMeasurePreserving.ae hrow
  have hs := (measurePreserving_snd (μ := brownianInputLaw n W)
    (ν := W.toMeasure)).quasiMeasurePreserving.ae hW.eval_zero_ae_eq_zero
  filter_upwards [hf, hs] with v hv hw
  exact ⟨hv, hw⟩

/-- O'Connell, Section 8: applying any lower path density preserves the
simultaneous zero starts of both drivers. In particular this applies to the
actual normalized lower Doob density used by the transition construction. -/
theorem row_lift_inputs_zero_withDensity_ae (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ρ : InputPaths n → ℝ≥0∞) :
    ∀ᵐ v : InputPaths n × C(ℝ≥0, ℝ)
      ∂((brownianInputLaw n W).withDensity ρ).prod W.toMeasure,
      (∀ i, v.1 i 0 = 0) ∧ v.2 0 = 0 := by
  have hac : ((brownianInputLaw n W).withDensity ρ).prod W.toMeasure ≪
      (brownianInputLaw n W).prod W.toMeasure :=
    (withDensity_absolutelyContinuous (brownianInputLaw n W) ρ).prod
      (Measure.AbsolutelyContinuous.refl W.toMeasure)
  exact (row_lift_inputs_zero_ae n W hW).filter_mono hac.ae_le

/-- O'Connell, Section 8: stopping small pinned drivers on the unit horizon
transfers the local correction estimate to the actual terminal lift. -/
theorem toda_row_lift_input_correction_bound (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ≥0) (v : InputPaths n) (w : C(ℝ≥0, ℝ)),
        t ≤ 1 → (t : ℝ) ≤ δ → (∀ i, v i 0 = 0) → w 0 = 0 →
        (∀ j : Fin (n + 2),
          pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v w j) ≤ δ) →
        ‖F t z.1 (p t v) (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩ -
          (z.1 + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1)))‖ ≤
            C * (t : ℝ) := by
  intro F p
  obtain ⟨δ, hδ, C, hC, hbound⟩ := toda_row_lift_local_correction_bound n z
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro t v w ht htδ hv hw hmax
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
  have hb := hbound a c ⟨t, ht⟩ ha hc htδ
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
  change ‖F 1 z.1 _ c ⟨t, ht⟩ - (z.1 + _)‖ ≤ C * (t : ℝ) at hb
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
  rwa [hD] at hb

/-- O'Connell, Section 8: a continuous lower Whittaker factor is bounded on
the lower projection of a compact test support. The bound applies to every
upper endpoint at which the test is nonzero. -/
theorem row_lift_lower_support_bound (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : Continuous ψ) (f : TodaState (n + 1) × TodaState n → ℝ)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, f (x, y) ≠ 0 → ‖ψ y‖ ≤ C := by
  -- Project the compact support before bounding the Whittaker factor.
  have hcompact : IsCompact (Prod.snd '' tsupport f) := hfc.image continuous_snd
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y hxy => ?_⟩
  apply (hC y ?_).trans (le_max_left _ _)
  exact ⟨(x, y), subset_closure hxy, rfl⟩

/-- O'Connell, Section 8: a killing factor between zero and one bounds the
normalized difference of two compact tests sharing their lower endpoint.
Only the compact lower projection, rather than all Whittaker values, is used. -/
theorem row_lift_weighted_test_difference_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (y₀ : TodaState n) (hψ₀ : 0 < ψ y₀)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℝ), 0 ≤ k → k ≤ 1 → ∀ x x' y,
        ‖(k * ψ y / ψ y₀) * (f (x, y) - f (x', y))‖ ≤ C := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hB₀ : 0 ≤ B := (norm_nonneg (f (0, y₀))).trans (hB (0, y₀))
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ hψ f hfc
  refine ⟨(D / ψ y₀) * (B + B), mul_nonneg (div_nonneg hD₀ hψ₀.le)
    (add_nonneg hB₀ hB₀), ?_⟩
  intro k hk hk₁ x x' y
  -- Outside the compact lower projection, both test values vanish.
  by_cases hz : f (x, y) = 0 ∧ f (x', y) = 0
  · rw [hz.1, hz.2, sub_self, mul_zero, norm_zero]
    exact mul_nonneg (div_nonneg hD₀ hψ₀.le) (add_nonneg hB₀ hB₀)
  have hDy : ‖ψ y‖ ≤ D := by
    by_cases hx : f (x, y) = 0
    · exact hD x' y fun hx' => hz ⟨hx, hx'⟩
    · exact hD x y hx
  have hfactor : ‖k * ψ y / ψ y₀‖ ≤ D / ψ y₀ := by
    rw [norm_div, norm_mul, Real.norm_eq_abs k, abs_of_nonneg hk,
      Real.norm_eq_abs (ψ y₀), abs_of_pos hψ₀]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg (ψ y)) hk₁).trans hDy) hψ₀.le
  rw [norm_mul]
  exact mul_le_mul hfactor ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
    (norm_nonneg _) (div_nonneg hD₀ hψ₀.le)

/-- O'Connell, Section 8: the nonnegative Toda killing potential makes its
path factor at most one, for every continuous lower input and every horizon. -/
theorem row_lift_killing_factor_le_one (n : ℕ) (t : ℝ≥0)
    (y : TodaState n) (v : InputPaths n) :
    IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
    0 < Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)))) ∧
    Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)))) ≤ 1 := by
  refine ⟨(show Continuous (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) from by fun_prop).intervalIntegrable _ _,
    Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
    (fun _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

/-- O'Connell, Section 8: compact lower support and a global Lipschitz
bound for the smooth compact test bound the weighted difference by the
distance between the upper endpoints. -/
theorem row_lift_weighted_test_lipschitz_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (y₀ : TodaState n) (hψ₀ : 0 < ψ y₀)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 ≤ k → k ≤ 1 → ∀ x x' y,
      ‖(k * ψ y / ψ y₀) * (f (x, y) - f (x', y))‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ hψ f hfc
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (by norm_num)
  refine ⟨(D / ψ y₀) * L, mul_nonneg (div_nonneg hD₀ hψ₀.le) L.coe_nonneg, ?_⟩
  intro k hk hk₁ x x' y
  by_cases hz : f (x, y) = 0 ∧ f (x', y) = 0
  · rw [hz.1, hz.2, sub_self, mul_zero, norm_zero]
    positivity
  have hDy : ‖ψ y‖ ≤ D := by
    by_cases hx : f (x, y) = 0
    · exact hD x' y fun hx' => hz ⟨hx, hx'⟩
    · exact hD x y hx
  have hfactor : ‖k * ψ y / ψ y₀‖ ≤ D / ψ y₀ := by
    rw [norm_div, norm_mul, Real.norm_eq_abs k, abs_of_nonneg hk,
      Real.norm_eq_abs (ψ y₀), abs_of_pos hψ₀]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg (ψ y)) hk₁).trans hDy) hψ₀.le
  have hd : ‖f (x, y) - f (x', y)‖ ≤ L * ‖x - x'‖ := by
    simpa only [dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero, max_eq_left (norm_nonneg _)] using hL.dist_le_mul (x, y) (x', y)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hfactor hd (norm_nonneg _) (div_nonneg hD₀ hψ₀.le)

/-- O'Connell, Section 8: a continuous pinned input has arbitrarily small
absolute maximum on a sufficiently short interval. -/
theorem row_lift_path_max_eventually_small (w : C(ℝ≥0, ℝ))
    (hw : w 0 = 0) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, pathAbsMax t.toNNReal w < a := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (w.continuous.continuousAt (x := 0))
    (a / 2) (half_pos ha)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht₀
  apply lt_of_le_of_lt ((pathAbsMax_le_iff_provider t.toNNReal w (a / 2)).2 ?_)
    (half_lt_self ha)
  intro u hu
  have hud : dist u 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]
    exact (show (u : ℝ) ≤ t by simpa only [Real.coe_toNNReal t ht₀.le] using
      (show (u : ℝ) ≤ (t.toNNReal : ℝ) from hu)).trans_lt ht
  have h := hbound hud
  rw [hw, dist_zero_right, Real.norm_eq_abs] at h
  exact h.le

/-- O'Connell, Section 8: the lower normalized density is jointly
continuous in the horizon and the original driving paths, with integrability
of the killing potential at every horizon. -/
theorem row_lift_density_continuous (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : Continuous ψ) (y : TodaState n) :
    (∀ (t : ℝ≥0) (v : InputPaths n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    Continuous (fun tv : ℝ≥0 × (InputPaths n × C(ℝ≥0, ℝ)) =>
      Real.exp (-(∫ r : ℝ in 0..(tv.1 : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + tv.2.1 i.succ r.toNNReal) -
          (y i.castSucc + tv.2.1 i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + tv.2.1 i tv.1) / ψ y) := by
  refine ⟨fun t v => (row_lift_killing_factor_le_one n t y v).1, ?_⟩
  have hi : Continuous (fun vr : (InputPaths n × C(ℝ≥0, ℝ)) × ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + vr.1.1 i.succ vr.2.toNNReal) -
        (y i.castSucc + vr.1.1 i.castSucc vr.2.toNNReal))) := by
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hJ : Continuous (fun tv : ℝ≥0 × (InputPaths n × C(ℝ≥0, ℝ)) =>
      ∫ r : ℝ in 0..(tv.1 : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + tv.2.1 i.succ r.toNNReal) -
          (y i.castSucc + tv.2.1 i.castSucc r.toNNReal))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · exact hi.comp (continuous_fst.snd.prodMk continuous_snd)
    · exact continuous_subtype_val.comp continuous_fst
  exact ((hJ.neg.rexp.mul (hψ.comp (continuous_pi fun i =>
    continuous_const.add (continuous_eval.comp
      (((continuous_apply i).comp continuous_snd.fst).prodMk continuous_fst))))).div_const _)

/-- O'Connell, Section 8: outside a small-input event, the weighted compact
test difference is bounded by a constant times the original product Brownian
maximum tail. All the full and restricted integrals are certified integrable. -/
theorem row_lift_discarded_test_bound (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (y : TodaState n) (hψy : 0 < ψ y)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Y := fun (t : ℝ≥0) (v : Ω) => fun i => y i + v.1 i t
    let R := fun (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v.1 i.succ r.toNNReal) -
          (y i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y t v) / ψ y
    let E := fun (t : ℝ≥0) (a : ℝ) =>
      {v : Ω | ∃ j : Fin (n + 2),
        a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    (∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v.1 i.succ r.toNNReal) -
        (y i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), 0 < t →
      ∀ (X X' : Ω → TodaState (n + 1)), Measurable X → Measurable X' →
      let g := fun v => R t v * (f (X v, Y t v) - f (X' v, Y t v))
      Integrable g μ ∧ ∀ (a : ℝ), 0 < a →
        IntegrableOn g (E t a) μ ∧
        ‖∫ v in E t a, g v ∂μ‖ ≤
          C * ((n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ))))) := by
  intro Ω μ Y R E
  refine ⟨fun t v => (row_lift_killing_factor_le_one n t y v.1).1, ?_⟩
  obtain ⟨C, hC₀, hC⟩ := row_lift_weighted_test_difference_bound n ψ hψ y hψy f hf hfc
  refine ⟨C, hC₀, ?_⟩
  intro t ht X X' hX hX' g
  have hY : Continuous (Y t) := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((continuous_eval_const t).comp
      ((continuous_apply i).comp continuous_fst))
  let J := fun v : Ω => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((y i.succ + v.1 i.succ r.toNNReal) -
      (y i.castSucc + v.1 i.castSucc r.toNNReal))
  have hJ : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 (t : ℝ)
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.add (continuous_eval.comp
      (((continuous_apply i.succ).comp continuous_fst.fst).prodMk
        (continuous_real_toNNReal.comp continuous_snd)))).sub
      (continuous_const.add (continuous_eval.comp
        (((continuous_apply i.castSucc).comp continuous_fst.fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))))).rexp
  have hR : Measurable (R t) :=
    ((hJ.neg.rexp.mul (hψ.comp hY)).div_const (ψ y)).measurable
  have hg : Measurable g := hR.mul
    ((hf.measurable.comp (hX.prodMk hY.measurable)).sub
      (hf.measurable.comp (hX'.prodMk hY.measurable)))
  have hgb (v : Ω) : ‖g v‖ ≤ C :=
    hC _ (row_lift_killing_factor_le_one n t y v.1).2.1.le
      (row_lift_killing_factor_le_one n t y v.1).2.2 (X v) (X' v) (Y t v)
  -- The bound supplies integrability under the original product Brownian law.
  have hgi : Integrable g μ :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hgb)
  refine ⟨hgi, fun a ha => ⟨hgi.integrableOn, ?_⟩⟩
  -- The finite Brownian maximum tail controls the discarded integral.
  have htail : μ.real (E t a) ≤
      (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (row_lift_input_max_tail_le n W hW t ht a ha)
    have hnonneg : 0 ≤ (n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * (t : ℝ)))) :=
      by positivity
    rw [ENNReal.toReal_ofReal hnonneg] at he
    exact he
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun v _ => hgb v)).trans
    (mul_le_mul_of_nonneg_left htail hC₀)

/-- O'Connell, Section 8: the discarded weighted compact test difference is
o(t), even after division by elapsed time. The two upper terminal maps may
depend on time; their common lower endpoint is the actual lower Brownian
endpoint in the normalized density. -/
theorem row_lift_discarded_test_div_time_tendsto (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (y : TodaState n) (hψy : 0 < ψ y)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (X X' : ℝ≥0 → InputPaths n × C(ℝ≥0, ℝ) → TodaState (n + 1))
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (a : ℝ) (ha : 0 < a) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Y := fun (t : ℝ≥0) (v : Ω) => fun i => y i + v.1 i t
    let R := fun (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v.1 i.succ r.toNNReal) -
          (y i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y t v) / ψ y
    let E := fun (t : ℝ≥0) =>
      {v : Ω | ∃ j : Fin (n + 2),
        a ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    let g := fun (t : ℝ≥0) (v : Ω) =>
      R t v * (f (X t v, Y t v) - f (X' t v, Y t v))
    (∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v.1 i.succ r.toNNReal) -
        (y i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ t : ℝ≥0, 0 < t → Integrable (g t) μ ∧ IntegrableOn (g t) (E t) μ) ∧
    Tendsto (fun t : ℝ => (∫ v in E t.toNNReal, g t.toNNReal v ∂μ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro Ω μ Y R E g
  obtain ⟨hcert, C, hC, hbound⟩ :=
    row_lift_discarded_test_bound n ψ hψ y hψy f hf hfc W hW
  refine ⟨hcert, ?_, ?_⟩
  · intro t ht
    have h := hbound t ht (X t) (X' t) (hX t) (hX' t)
    exact ⟨h.1, (h.2 a ha).1⟩
  -- The same Gaussian tail remains negligible after dividing by time.
  have hlim := (row_lift_max_tail_div_time_tendsto n a ha).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht₀
  have h := ((hbound t.toNNReal ht' (X t.toNNReal) (X' t.toNNReal)
    (hX t.toNNReal) (hX' t.toNNReal)).2 a ha).2
  change ‖(∫ v in E t.toNNReal, g t.toNNReal v ∂μ)‖ ≤ _ at h
  rw [norm_div, Real.norm_eq_abs t, abs_of_pos ht₀]
  calc
    _ ≤ (C * ((n + 2 : ℝ) *
        (4 * Real.exp (-(a ^ 2) / (2 * (t.toNNReal : ℝ)))))) / t :=
      div_le_div_of_nonneg_right h ht₀.le
    _ = C * (((n + 2 : ℝ) * (4 * Real.exp (-(a ^ 2) / (2 * t)))) / t) := by
      rw [Real.coe_toNNReal t ht₀.le, mul_div_assoc]

/-- O'Connell, Section 8: the actual terminal upper row is continuous in
the original lower and scalar input paths at every fixed horizon. -/
theorem row_lift_input_terminal_continuous (n : ℕ) (t : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun v : InputPaths n =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    Continuous (fun v : InputPaths n × C(ℝ≥0, ℝ) =>
      F t z.1 (p v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩) := by
  intro F p
  have hp : Continuous p := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
    exact continuous_pi fun i => continuous_const.add (continuous_eval.comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd.subtype_val))
  have hw : Continuous (RowLiftAux.scalarArc 0 t) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd.subtype_val))).sub
        ((continuous_eval_const 0).comp continuous_fst)
  exact (continuous_eval_const (⟨t, le_rfl⟩ : Iic t)).comp
    (((Classical.choose_spec (exists_toda_row_lift_path n)).1 t).comp
      (continuous_const.prodMk ((hp.comp continuous_fst).prodMk (hw.comp continuous_snd))))

end PathLaws.Polymer.OCY
