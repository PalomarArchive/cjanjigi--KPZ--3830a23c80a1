module

public import ErgodicTheory.Endomorphism.Pointwise
public import Mathlib.Dynamics.Ergodic.Function

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace KPZErgodicity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ergodicity identifies the invariant-field conditional expectation in
`ErgodicTheory.tendsto_cesaro_of_measurePreserving` with the mean; this is the
conditional-expectation step for run KM-PROVE-STATIONARY-L1-ERGODIC. -/
theorem condExp_invariants_ae_eq_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : Ergodic T μ) (f : Ω → ℝ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ => ∫ ω, f ω ∂μ := by
  -- The conditional expectation is literally invariant and hence almost surely constant.
  have hm : Measurable[MeasurableSpace.invariants T]
      (μ[f | MeasurableSpace.invariants T]) := stronglyMeasurable_condExp.measurable
  have hinv := MeasurableSpace.comp_eq_of_measurable_invariants hm
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀
    ((hm.mono (MeasurableSpace.invariants_le T) le_rfl).nullMeasurable)
    (Filter.Eventually.of_forall (fun x => congrFun hinv x))
  -- Its integral identifies the constant on the probability space.
  have heq : c = ∫ ω, f ω ∂μ := by
    calc
      c = ∫ _ : Ω, c ∂μ := by simp
      _ = ∫ ω, μ[f | MeasurableSpace.invariants T] ω ∂μ :=
        (integral_congr_ae hc).symm
      _ = ∫ ω, f ω ∂μ := integral_condExp (MeasurableSpace.invariants_le T)
  simpa only [heq, Function.const_def] using hc

/-- Integrability of finite orbit averages and their absolute deviations, as used
with `ErgodicTheory.tendsto_cesaro_of_measurePreserving` in run
KM-PROVE-STATIONARY-L1-ERGODIC. -/
theorem integrable_cesaro_and_abs_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (f : Ω → ℝ)
    (hf : Integrable f μ) (m : ℕ) :
    Integrable (fun ω => (∑ j ∈ Finset.range m, f (T^[j] ω)) / (m : ℝ)) μ ∧
    Integrable (fun ω => |(∑ j ∈ Finset.range m, f (T^[j] ω)) / (m : ℝ) -
      (∫ ω, f ω ∂μ)|) μ := by
  -- Each iterate preserves the measure; finite sums and scaling preserve integrability.
  have hs : Integrable (fun ω => ∑ j ∈ Finset.range m, f (T^[j] ω)) μ := by
    apply integrable_finsetSum
    intro j hj
    exact (hT.iterate j).integrable_comp_of_integrable hf
  have ha := hs.div_const (m : ℝ)
  exact ⟨ha, (ha.sub (integrable_const _)).abs⟩

/-- Bounded inputs have L¹-convergent orbit averages by the accepted
`ErgodicTheory.tendsto_cesaro_of_measurePreserving` theorem, for run
KM-PROVE-STATIONARY-L1-ERGODIC. -/
theorem tendsto_cesaro_integral_abs_sub_of_bounded
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (he : Ergodic T μ) (f : Ω → ℝ)
    (hf : Integrable f μ) (C : ℝ) (hbound : ∀ ω, |f ω| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ω,
      |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω)) -
        (∫ ω, f ω ∂μ)| ∂μ) atTop (𝓝 0) := by
  -- Ergodicity identifies the almost-everywhere Birkhoff limit with the mean.
  have hpoint := ErgodicTheory.tendsto_cesaro_of_measurePreserving μ T hT f hf
  have hmean := condExp_invariants_ae_eq_integral μ T he f
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω)) -
        (∫ ω, f ω ∂μ)|) atTop (𝓝 0) := by
    filter_upwards [hpoint, hmean] with ω hw hc
    rw [hc] at hw
    simpa only [sub_self, abs_zero] using (hw.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ ω, f ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)))).abs
  -- The bound on f also bounds every positive-length average.
  have havg (n : ℕ) (ω : Ω) :
      |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω))| ≤ C := by
    have hn : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    calc
      _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range (n + 1), |f (T^[j] ω)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ _j ∈ Finset.range (n + 1), C := by
        gcongr with j hj
        exact hbound _
      _ = C := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  -- A constant integrable majorant allows dominated convergence.
  have hdom (n : ℕ) (ω : Ω) :
      ‖|(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω)) -
        (∫ ω, f ω ∂μ)|‖ ≤ C + |∫ ω, f ω ∂μ| := by
    rw [Real.norm_eq_abs, abs_abs]
    calc
      _ ≤ |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω))| + |∫ ω, f ω ∂μ| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω)) 0 (∫ ω, f ω ∂μ)
      _ ≤ _ := add_le_add (havg n ω) le_rfl
  have hint := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => C + |∫ ω, f ω ∂μ|)
    (fun n => by
      have h := (integrable_cesaro_and_abs_sub μ T hT f hf (n + 1)).2
      simpa only [div_eq_mul_inv, mul_comm] using h.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hdom n)) hlim
  simpa only [integral_zero] using hint


private theorem exists_clipped_approximation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hm : Measurable f) (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Ω → ℝ, Measurable b ∧ Integrable b μ ∧
      (∃ C : ℝ, ∀ ω, |b ω| ≤ C) ∧
      Integrable (fun ω => |f ω - b ω|) μ ∧ (∫ ω, |f ω - b ω| ∂μ) < ε := by
  -- Clip at increasing finite levels; the clipping error is dominated by |f|.
  let b : ℕ → Ω → ℝ := fun n ω => max (-(n : ℝ)) (min (f ω) (n : ℝ))
  have hbm (n : ℕ) : Measurable (b n) :=
    measurable_const.max (hm.min measurable_const)
  have hbb (n : ℕ) (ω : Ω) : |b n ω| ≤ (n : ℝ) := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_right _ _)⟩
  have hbi (n : ℕ) : Integrable (b n) μ :=
    Integrable.of_bound (hbm n).aestronglyMeasurable n
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hbb n ω)
  have herr (n : ℕ) (ω : Ω) : |f ω - b n ω| ≤ |f ω| := by
    dsimp only [b]
    rcases le_total (f ω) (n : ℝ) with h | h
    · rw [min_eq_left h]
      rcases le_total (-(n : ℝ)) (f ω) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith [show (0 : ℝ) ≤ n by positivity]
    · rw [min_eq_right h, max_eq_right (neg_le_self (Nat.cast_nonneg n)),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith [show (0 : ℝ) ≤ n by positivity]
  have hlim (ω : Ω) : Tendsto (fun n => |f ω - b n ω|) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge |f ω|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hfn : |f ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp only [b, min_eq_left ((le_abs_self _).trans hfn),
      max_eq_right (abs_le.mp hfn).1, sub_self, abs_zero]
  have hint : Tendsto (fun n => ∫ ω, |f ω - b n ω| ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω => |f ω|) (fun n => by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (hm.sub (hbm n)).norm.aestronglyMeasurable)
      hf.abs (fun n => Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_abs] using herr n ω)
      (Eventually.of_forall hlim)
  obtain ⟨n, hn⟩ := (hint.eventually (gt_mem_nhds hε)).exists
  exact ⟨b n, hbm n, hbi n, ⟨n, hbb n⟩, (hf.sub (hbi n)).abs, hn⟩


private theorem integral_abs_average_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (f : Ω → ℝ)
    (hf : Integrable f μ) (n : ℕ) :
    (∫ ω, |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
      f (T^[j] ω))| ∂μ) ≤ ∫ ω, |f ω| ∂μ := by
  -- The absolute value of an average is bounded by the average of absolute values.
  have hn : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
  have hi (j : ℕ) : Integrable (fun ω => |f (T^[j] ω)|) μ :=
    (hT.iterate j).integrable_comp_of_integrable hf.abs
  have hmajor : Integrable (fun ω => (((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), |f (T^[j] ω)|)) μ :=
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul _
  have havg : Integrable (fun ω => |(((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), f (T^[j] ω))|) μ := by
    have h := (integrable_cesaro_and_abs_sub μ T hT f hf (n + 1)).1
    simpa only [div_eq_mul_inv, mul_comm] using h.abs
  have hbound (ω : Ω) :
      |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω))| ≤
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), |f (T^[j] ω)|) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn.le)
  -- Every iterate has the same integral, so the mean of the bounds is unchanged.
  calc
    _ ≤ ∫ ω, (((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), |f (T^[j] ω)|) ∂μ :=
      integral_mono havg hmajor hbound
    _ = (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (n + 1), ∫ ω, |f (T^[j] ω)| ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
    _ = ∫ ω, |f ω| ∂μ := by
      have heq (j : ℕ) : (∫ ω, |f (T^[j] ω)| ∂μ) = ∫ ω, |f ω| ∂μ := by
        have hmeas : AEStronglyMeasurable (fun ω => |f ω|) (Measure.map (T^[j]) μ) := by
          rw [(hT.iterate j).map_eq]
          exact hf.abs.aestronglyMeasurable
        have hm := integral_map (hT.iterate j).measurable.aemeasurable hmeas
        rw [(hT.iterate j).map_eq] at hm
        exact hm.symm
      simp only [heq]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

private theorem tendsto_cesaro_integral_abs_sub_measurable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (he : Ergodic T μ) (f : Ω → ℝ)
    (hf : Integrable f μ) (hm : Measurable f) :
    Tendsto (fun n : ℕ => ∫ ω,
      |(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (T^[j] ω)) -
        (∫ ω, f ω ∂μ)| ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  -- Approximate f by a bounded clipping in L¹.
  obtain ⟨b, _, hbi, ⟨C, hC⟩, herri, herr⟩ :=
    exists_clipped_approximation f hm hf (show 0 < ε / 4 by positivity)
  have hb := tendsto_cesaro_integral_abs_sub_of_bounded μ T hT he b hbi C hC
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  let A : (Ω → ℝ) → Ω → ℝ := fun g ω =>
    (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range (n + 1), g (T^[j] ω)
  have hA (g : Ω → ℝ) (hg : Integrable g μ) : Integrable (A g) μ := by
    have h := (integrable_cesaro_and_abs_sub μ T hT g hg (n + 1)).1
    simpa only [A, div_eq_mul_inv, mul_comm] using h
  have hAb : Integrable (fun ω => |A b ω - ∫ ω, b ω ∂μ|) μ :=
    ((hA b hbi).sub (integrable_const _)).abs
  have hAf : Integrable (fun ω => |A f ω - ∫ ω, f ω ∂μ|) μ :=
    ((hA f hf).sub (integrable_const _)).abs
  have hdiff : Integrable (fun ω => |A (f - b) ω|) μ := (hA (f - b) (hf.sub hbi)).abs
  have hlin (ω : Ω) : A (f - b) ω = A f ω - A b ω := by
    simp only [A, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  -- The means differ by at most the L¹ clipping error.
  have hmean : |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)| ≤ ∫ ω, |f ω - b ω| ∂μ := by
    rw [← integral_sub hf hbi]
    exact abs_integral_le_integral_abs
  have hsmall : (∫ ω, |A b ω - ∫ ω, b ω ∂μ| ∂μ) < ε / 2 := by
    have h := hN n hn
    simpa only [A, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] using h
  have herror : (∫ ω, |A (f - b) ω| ∂μ) ≤ ∫ ω, |f ω - b ω| ∂μ := by
    simpa only [A, Pi.sub_apply] using integral_abs_average_le μ T hT (f - b) (hf.sub hbi) n
  have htriangle (ω : Ω) : |A f ω - ∫ ω, f ω ∂μ| ≤
      |A (f - b) ω| + |A b ω - ∫ ω, b ω ∂μ| +
        |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)| := by
    rw [hlin]
    have h := abs_sub_le (A f ω) (A b ω) (∫ ω, f ω ∂μ)
    have h' := abs_sub_le (A b ω) (∫ ω, b ω ∂μ) (∫ ω, f ω ∂μ)
    rw [abs_sub_comm (∫ ω, b ω ∂μ) (∫ ω, f ω ∂μ)] at h'
    linarith
  have hint : (∫ ω, |A f ω - ∫ ω, f ω ∂μ| ∂μ) ≤
      (∫ ω, |A (f - b) ω| ∂μ) + (∫ ω, |A b ω - ∫ ω, b ω ∂μ| ∂μ) +
        |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)| := by
    calc
      _ ≤ ∫ ω, (|A (f - b) ω| + |A b ω - ∫ ω, b ω ∂μ| +
        |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)|) ∂μ :=
        integral_mono hAf ((hdiff.add hAb).add (integrable_const _)) htriangle
      _ = _ := by
        change (∫ ω, (((fun ω : Ω => |A (f - b) ω|) +
          (fun ω : Ω => |A b ω - ∫ ω, b ω ∂μ|)) +
          (fun _ : Ω => |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)|)) ω ∂μ) = _
        simp only [Pi.add_apply]
        rw [integral_add (f := fun ω => |A (f - b) ω| + |A b ω - ∫ ω, b ω ∂μ|) (g := fun _ => |(∫ ω, f ω ∂μ) - (∫ ω, b ω ∂μ)|) (hdiff.add hAb) (integrable_const _), integral_add hdiff hAb]
        simp
  have hnonneg : 0 ≤ ∫ ω, |A f ω - ∫ ω, f ω ∂μ| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change (∫ ω, |A f ω - ∫ ω, f ω ∂μ| ∂μ) < ε
  linarith

/-- L¹ convergence of ergodic Cesàro averages for an integrable function, from
`ErgodicTheory.tendsto_cesaro_of_measurePreserving` and the clipping argument
of run KM-PROVE-STATIONARY-L1-ERGODIC. -/
theorem tendsto_integral_abs_cesaro_sub_integral
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (he : Ergodic T μ) (f : Ω → ℝ)
    (hf : Integrable f μ) :
    Tendsto (fun m : ℕ => ∫ ω,
      |((∑ j ∈ Finset.range m, f (T^[j] ω)) / (m : ℝ)) -
        (∫ ω, f ω ∂μ)| ∂μ) atTop (𝓝 0) := by
  -- Pass to a measurable representative and preserve every orbit value almost surely.
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmean : (∫ ω, f ω ∂μ) = ∫ ω, g ω ∂μ := integral_congr_ae hfg
  have horbit (j : ℕ) : (fun ω => f (T^[j] ω)) =ᵐ[μ] fun ω => g (T^[j] ω) :=
    (hT.iterate j).quasiMeasurePreserving.ae hfg
  have hsum (m : ℕ) : (fun ω => ∑ j ∈ Finset.range m, f (T^[j] ω)) =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range m, g (T^[j] ω)) := by
    filter_upwards [ae_all_iff.mpr horbit] with ω hω
    exact Finset.sum_congr rfl (fun j _ => hω j)
  have hlim := tendsto_cesaro_integral_abs_sub_measurable μ T hT he g (hf.congr hfg) hg
  -- The positive-length sequence is the successor shift of the requested sequence.
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hlim.congr'
  filter_upwards [] with n
  apply integral_congr_ae
  filter_upwards [hsum (n + 1)] with ω hω
  rw [hω, hmean, div_eq_mul_inv, mul_comm]


end KPZErgodicity
