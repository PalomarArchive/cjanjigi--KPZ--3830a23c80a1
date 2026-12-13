module

public import PathLaws.Frozen.BI.P19StoppedProduct.StoppedItoFunctional
public import PathLaws.Frozen.BI.P19StoppedProduct.StoppedDriftFunctional
public import PathLaws.Brownian.FeynmanKacStoppedProductAux

/-! # Stopped Itô calculations with specified versions

The ordered path functionals and their estimates in [BI-4.5].
-/

@[expose] public section
namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The defining time integral of `J_{σ,τ}` exists on the entire continuous path carrier, as required by [BI-3.4] and [BI-4.5]. -/
theorem stoppedItoFunctional_integrable_provider {T : ℝ≥0} (r : {f : ℝ → ℝ // ContDiff ℝ 2 f}) (d : C(Iic T, ℝ)) (σ : Iic T) (τ : {v : Iic T // σ ≤ v}) :
    Integrable (fun v : Iic T => deriv (deriv r.1) (d v)) ((occupationTimeMeasure T).restrict {v | σ < v ∧ v ≤ τ.1}) := by
  have hderiv : ContDiff ℝ 1 (deriv r.1) := (contDiff_succ_iff_deriv.mp r.2).2.2
  have hc : Continuous (fun v : Iic T => deriv (deriv r.1) (d v)) := (hderiv.continuous_deriv le_rfl).comp d.continuous
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
/-- The defining time integral of `A_j` exists for every continuous path and drift on the finite horizon, as required by [BI-4.5]. -/
theorem stoppedDriftFunctional_integrable_provider {T : ℝ≥0} (r : {f : ℝ → ℝ // ContDiff ℝ 2 f}) (d u : C(Iic T, ℝ)) (σ : Iic T) (τ : {v : Iic T // σ ≤ v}) :
    Integrable (fun v : Iic T => deriv r.1 (d v) * u v) ((occupationTimeMeasure T).restrict {v | σ < v ∧ v ≤ τ.1}) := by
  have hc : Continuous (fun v : Iic T => deriv r.1 (d v) * u v) := ((r.2.continuous_deriv (by norm_num)).comp d.continuous).mul u.continuous
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
/-- A bounded continuous adapted time integrand has square-integrable stopped occupation integrals. This supplies the drift moment in [BI-4.5]. -/
theorem memLp_stopped_time_integral_of_bound {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (Q : Measure Ω) [IsProbabilityMeasure Q] (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (hH : IsContinuousAdaptedOn ℱ T Q H) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ v : Iic T, ∀ w, |H v.1 w| ≤ C) (σ τ : Ω → Iic T)
    (hσ : IsStoppingTime ℱ (fun w => ((σ w).1 : WithTop ℝ≥0))) (hτ : IsStoppingTime ℱ (fun w => ((τ w).1 : WithTop ℝ≥0))) :
    MemLp (fun w => ∫ v in Ioc (σ w) (τ w), H v.1 w ∂occupationTimeMeasure T) 2 Q := by
  let : IsFiniteMeasure (timeProbabilityMeasure T Q) := by unfold timeProbabilityMeasure; infer_instance
  have hm : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2 (timeProbabilityMeasure T Q) := by
    apply MemLp.of_bound ((aestronglyMeasurable_predictable_of_continuous_adapted hH).mono (predictable_le_product ℱ)) C
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T Q] with z hz
    exact (show ‖H z.1 z.2‖ ≤ C by simpa only [Real.norm_eq_abs] using hb ⟨z.1, hz.2⟩ z.2)
  have hs := (stoppedIntervalIntegrand_mem_and_approx_of_continuous_adapted_provider H hH hm σ τ hσ hτ).1
  let F := fun z : ℝ≥0 × Ω => stoppedIntervalIntegrand H σ τ z.1 z.2
  have hi := (integral_timeProbabilityMeasure_occupation Q T F (hs.integrable one_le_two)).1
  have hmem : MemLp (fun w => ∫ v : Iic T, F (v.1, w) ∂occupationTimeMeasure T) 2 Q := by
    apply MemLp.of_bound hi.aestronglyMeasurable (C * (occupationTimeMeasure T).real univ)
    exact Filter.Eventually.of_forall fun w => norm_integral_le_of_norm_le_const (μ := occupationTimeMeasure T) (f := fun v : Iic T => F (v.1, w)) (C := C)
      (Filter.Eventually.of_forall fun v => by
        dsimp only [F, stoppedIntervalIntegrand]
        split
        · simpa only [Real.norm_eq_abs] using hb v w
        · simpa only [norm_zero] using hC)
  have he (w : Ω) : (∫ v : Iic T, F (v.1, w) ∂occupationTimeMeasure T) = ∫ v in Ioc (σ w) (τ w), H v.1 w ∂occupationTimeMeasure T := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      simp only [F, stoppedIntervalIntegrand, Set.indicator, mem_Ioc, Subtype.coe_lt_coe, Subtype.coe_le_coe]
  exact hmem.ae_eq (Filter.Eventually.of_forall he)

/-- Bounded continuous stopped inputs have elementary approximants whose
coefficients are their literal deterministic left samples. Continuity and
the two null mask boundaries give convergence in L²; [BI-4.5]. -/
theorem stoppedIntervalInput_left_approximation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (H : ℝ≥0 → Ω → ℝ) (hH : IsContinuousAdaptedOn ℱ T Q H)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ u : Iic T, ∀ w, |H u.1 w| ≤ C)
    (σ τ : Ω → Iic T)
    (hσ : IsStoppingTime ℱ (fun w => ((σ w).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun w => ((τ w).1 : WithTop ℝ≥0))) :
    ∃ (f : elementaryIntegralDomain ℱ T Q) (K : ℕ → PredictableElementary ℱ T Q),
      (∀ᵐ z ∂timeProbabilityMeasure T Q,
        f.1 z = stoppedIntervalIntegrand H σ τ z.1 z.2) ∧
      (∀ n (v : Iic T) w, (K n).process v.1 w =
        (TimePartition.uniform T n).leftStep
          (fun u => if σ w < u ∧ u ≤ τ w then H u.1 w else 0) v) ∧
      Tendsto (fun n => elementaryDomainInclusion
        ⟨(K n).memLp_process_provider.toLp (fun z => (K n).process z.1 z.2),
          K n, (K n).memLp_process_provider.coeFn_toLp⟩)
        atTop (𝓝 f) := by
  classical
  let μ := timeProbabilityMeasure T Q
  have : IsFiniteMeasure μ := by unfold μ timeProbabilityMeasure; infer_instance
  let p := TimePartition.uniform T
  let G := stoppedIntervalIntegrand H σ τ
  have hGa (u : Iic T) : Measurable[ℱ u.1] (G u.1) := by
    have hs : MeasurableSet[ℱ u.1] {w | (σ w).1 < u.1} := by
      simpa only [WithTop.coe_lt_coe] using hσ.measurableSet_lt u.1
    have ht : MeasurableSet[ℱ u.1] {w | u.1 ≤ (τ w).1} := by
      simpa only [WithTop.coe_le_coe] using hτ.measurableSet_ge u.1
    exact ((hH.1 u).piecewise (hs.inter ht) measurable_const)
  have hGb (u : Iic T) (w) : |G u.1 w| ≤ C := by
    dsimp only [G, stoppedIntervalIntegrand]
    split
    · exact hb u w
    · simpa only [abs_zero] using hC
  let K (n : ℕ) : PredictableElementary ℱ T Q := {
    count := (p n).count
    left := fun k => (p n).point k.castSucc
    right := fun k => (p n).point k.succ
    left_le_right := fun k => (p n).monotone_point (Fin.castSucc_le_succ k)
    coeff := fun k => G ((p n).point k.castSucc).1
    measurable_coeff := fun k => hGa _
    memLp_coeff := fun k => MemLp.of_bound
      (((hGa _).mono (ℱ.le _) le_rfl).aestronglyMeasurable) C
      (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hGb _ w) }
  let V (n : ℕ) (z : ℝ≥0 × Ω) := (K n).process z.1 z.2
  have hVm n : MemLp (V n) 2 μ := (K n).memLp_process_provider
  have hstep n (v : Iic T) w : V n (v.1, w) = (p n).leftStep
      (fun u => if σ w < u ∧ u ≤ τ w then H u.1 w else 0) v := by
    dsimp only [V, K, PredictableElementary.process, TimePartition.leftStep]
    apply Finset.sum_congr rfl
    intro k _
    rw [Set.indicator_apply]
    rfl
  have hHmem : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2 μ := by
    apply MemLp.of_bound
      ((aestronglyMeasurable_predictable_of_continuous_adapted hH).mono
        (predictable_le_product ℱ)) C
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T Q] with z hz
    simpa only [Real.norm_eq_abs] using hb ⟨z.1, hz.2⟩ z.2
  obtain ⟨hGmem, f, hf, _⟩ :=
    stoppedIntervalIntegrand_mem_and_approx_of_continuous_adapted_provider H hH hHmem σ τ hσ hτ
  -- Random endpoints are null in the time coordinate, without any independence assumption.
  have hne (κ : Ω → Iic T)
      (hκ : IsStoppingTime ℱ (fun w => ((κ w).1 : WithTop ℝ≥0))) :
      ∀ᵐ z ∂μ, z.1 ≠ (κ z.2).1 := by
    have hκm : Measurable (fun w => (κ w).1) := by
      apply measurable_of_Iic
      intro q
      change MeasurableSet {w | (κ w).1 ≤ q}
      apply (ℱ.le q)
      simpa only [WithTop.coe_le_coe] using hκ.measurableSet_le q
    have hp : MeasurePreserving (fun v : Iic T => v.1) (occupationTimeMeasure T)
        (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :=
      ⟨by fun_prop, map_occupationTimeMeasure_nnreal T⟩
    have hsingle w : ∀ᵐ v ∂Measure.map Real.toNNReal
        (volume.restrict (Icc (0 : ℝ) (T : ℝ))), v ≠ (κ w).1 := by
      rw [← hp.map_eq]
      apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_singleton _).compl).mpr
      filter_upwards [(occupationTimeMeasure T).ae_ne (κ w)] with v hv
      exact fun he => hv (Subtype.ext he)
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst (hκm.comp measurable_snd)).compl).mpr
    exact (Measure.ae_ae_comm
      (measurableSet_eq_fun measurable_fst (hκm.comp measurable_snd)).compl).mpr
        (Eventually.of_forall hsingle)
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => V n z) atTop (𝓝 (G z.1 z.2)) := by
    have hc : ∀ᵐ z ∂μ, Continuous (fun u : Iic T => H u.1 z.2) :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hH.2
    filter_upwards [hc, hne σ hσ, hne τ hτ, ae_timeProbabilityMeasure_mem_Ioc T Q]
      with z hc hs ht hz
    let v : Iic T := ⟨z.1, hz.2⟩
    choose k hk using (fun n => (p n).exists_cell v hz.1)
    have hh := TimePartition.tendsto_masked_cell_left p (TimePartition.tendsto_mesh_uniform T)
      (fun u => H u.1 z.2) hc (σ z.2) (τ z.2) v
      (fun he => hs (congrArg Subtype.val he)) (fun he => ht (congrArg Subtype.val he)) k hk
    have he n : V n z = if σ z.2 < (p n).point (k n).castSucc ∧
        (p n).point (k n).castSucc ≤ τ z.2 then H ((p n).point (k n).castSucc).1 z.2 else 0 :=
      (hstep n v z.2).trans ((p n).leftStep_eq _ v (k n) (hk n))
    exact hh.congr (fun n => (he n).symm)
  have hVb n : ∀ᵐ z ∂μ, ‖V n z‖ ≤ C := by
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T Q] with z hz
    obtain ⟨k, hk⟩ := (p n).exists_cell ⟨z.1, hz.2⟩ hz.1
    rw [hstep n ⟨z.1, hz.2⟩, (p n).leftStep_eq _ _ k hk, Real.norm_eq_abs]
    exact hGb _ _
  have hui : UnifIntegrable V 2 μ :=
    (unifIntegrable_const (ι := ℕ) (p := 2) (by norm_num) (by norm_num)
      (memLp_const C : MemLp (fun _ : ℝ≥0 × Ω => C) 2 μ)).ae_mono
      (fun n => (hVm n).aestronglyMeasurable) (fun n => (hVb n).mono (fun z hz => by
        simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC] using ENNReal.ofReal_le_ofReal hz))
  have hLp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun n => (hVm n).aestronglyMeasurable) hGmem hui hlim
  refine ⟨f, K, hf, hstep, ?_⟩
  apply tendsto_subtype_rng.mpr
  have he : hGmem.toLp (fun z => G z.1 z.2) = f.1 := by
    apply Lp.ext
    exact hGmem.coeFn_toLp.trans (EventuallyEq.symm hf)
  rw [← he]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hGmem).mpr
  apply hLp.congr'
  exact Eventually.of_forall fun n =>
    (eLpNorm_congr_ae ((hVm n).coeFn_toLp.sub EventuallyEq.rfl)).symm

/-- Stopped integral versions for specified Brownian motion in the full
filtration, constructed from deterministic left samples; [BI-4.5]. -/
theorem exists_stopped_pair_integrals
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Q : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B Q)
    (p : Fin 2 → Fin 2 → ι) (H : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hH : ∀ j, IsContinuousAdaptedOn ℱ T Q (H j))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ j (u : Iic T) w, |H j u.1 w| ≤ C)
    (σ τ : Fin 2 → Ω → Iic T)
    (hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0)))
    (hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0))) :
    ∃ (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
      (I : Fin 2 → Fin 2 → Iic T → Ω → ℝ),
      (∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q,
        (f j).1 z = stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ∧
      (∀ j k, IsContinuousBrownianIntegral hB (p j k) (f j) (I j k)) ∧
      ∃ K : Fin 2 → ℕ → PredictableElementary ℱ T Q,
        (∀ j n (v : Iic T) w, (K j n).process v.1 w =
          (TimePartition.uniform T n).leftStep
            (fun u => if σ j w < u ∧ u ≤ τ j w then H j u.1 w else 0) v) ∧
        (∀ j k (u : Iic T), TendstoInMeasure Q
          (fun n => (K j n).brownianSum B (p j k) u) atTop (I j k u)) := by
  let := hB.probability
  choose f K hf hstep hlim using fun j =>
    stoppedIntervalInput_left_approximation (H j) (hH j) C hC (hb j)
      (σ j) (τ j) (hσ j) (hτ j)
  choose I hI using fun j k => exists_continuousBrownianIntegral_provider hB (p j k) (f j)
  refine ⟨f, I, hf, hI, K, hstep, ?_⟩
  intro j k u
  -- The same left samples pass through the completed elementary isometry.
  let fn : ℕ → elementaryIntegralDomain ℱ T Q := fun n => elementaryDomainInclusion
    ⟨(K j n).memLp_process_provider.toLp (fun z => (K j n).process z.1 z.2),
      K j n, (K j n).memLp_process_provider.coeFn_toLp⟩
  have ht := tendstoInMeasure_of_tendsto_Lp
    (tendsto_brownianIntegralL2_provider hB (p j k) u fn (f j) (hlim j))
  exact ht.congr (fun n => brownianIntegralL2_elementary_provider hB (p j k) u
    (K j n) (fn n) (K j n).memLp_process_provider.coeFn_toLp) ((hI j k).2.2 u).symm

/-- The supplied stopped integral versions have mean zero, variance-two
isometry, and zero cross moment for disjoint pairs. The four covariance
entries vanish even for full-filtration integrands; [BI-4.5]. -/
theorem stopped_pair_moments_of_integrals
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Q : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B Q)
    (p : Fin 2 → Fin 2 → ι) (hp : Function.Injective (Function.uncurry p))
    (H : Fin 2 → ℝ≥0 → Ω → ℝ) (σ τ : Fin 2 → Ω → Iic T)
    (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
    (I : Fin 2 → Fin 2 → Iic T → Ω → ℝ)
    (hf : ∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q,
      (f j).1 z = stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2)
    (hI : ∀ j k, IsContinuousBrownianIntegral hβ (p j k) (f j) (I j k)) :
    let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
    (∀ j, MemLp (M j) 2 Q ∧ Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧
    (∀ j, MemLp (fun z => stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) 2
        (timeProbabilityMeasure T Q) ∧
      Integrable (fun z => (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2)
        (timeProbabilityMeasure T Q) ∧ Integrable (fun w => (M j w) ^ 2) Q ∧
      (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ z,
        (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2 ∂timeProbabilityMeasure T Q) ∧
    Integrable (fun w => M 0 w * M 1 w) Q ∧ (∫ w, M 0 w * M 1 w ∂Q) = 0 := by
  classical
  let := hβ.probability
  let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
  have hImem j k := (hI j k).memLp_and_zero_provider.1 ⟨T, le_rfl⟩
  have hMmem j : MemLp (M j) 2 Q := (hImem j 1).sub (hImem j 0)
  have hrep j : M j =ᵐ[Q] fun w => brownianIntegralL2 hβ (p j 1) ⟨T, le_rfl⟩ (f j) w - brownianIntegralL2 hβ (p j 0) ⟨T, le_rfl⟩ (f j) w :=
    ((hI j 1).2.2 ⟨T, le_rfl⟩).sub ((hI j 0).2.2 ⟨T, le_rfl⟩)
  have hpair j : p j 1 ≠ p j 0 := by
    intro he
    have h := congrArg Prod.snd (hp (a₁ := (j, 1)) (a₂ := (j, 0)) he)
    exact (by decide : (1 : Fin 2) ≠ 0) h
  have hcross a b : p 0 a ≠ p 1 b := by
    intro he
    have h := congrArg Prod.fst (hp (a₁ := (0, a)) (a₂ := (1, b)) he)
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hmean j k : (∫ w, I j k ⟨T, le_rfl⟩ w ∂Q) = 0 := (integral_congr_ae ((hI j k).2.2 ⟨T, le_rfl⟩)).trans (integral_brownianIntegralL2_provider hβ (p j k) ⟨T, le_rfl⟩ (f j)).2
  have hMmean j : (∫ w, M j w ∂Q) = 0 := by
    rw [show M j = fun w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w from rfl, integral_sub ((hImem j 1).integrable one_le_two) ((hImem j 0).integrable one_le_two), hmean, hmean, sub_self]
  -- The diagonal covariance gives variance two for a coordinate difference.
  have hiso j : (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ z, (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2 ∂timeProbabilityMeasure T Q := by
    have hh := (brownianIntegralL2_difference_cross_provider hβ (p j 1) (p j 0) (p j 1) (p j 0) ⟨T, le_rfl⟩ ⟨T, le_rfl⟩ (f j) (f j)).2.2
    simp only [min_self, Matrix.one_apply, hpair j, (hpair j).symm, ite_true, ite_false, sub_zero, one_add_one_eq_two, ← sq] at hh
    calc _ = ∫ w, (brownianIntegralL2 hβ (p j 1) ⟨T, le_rfl⟩ (f j) w - brownianIntegralL2 hβ (p j 0) ⟨T, le_rfl⟩ (f j) w) ^ 2 ∂Q := by
          apply integral_congr_ae
          filter_upwards [hrep j] with w hw
          exact congrArg (fun r : ℝ => r ^ 2) hw
      _ = 2 * ∫ z, ((f j).1 z) ^ 2 ∂timeProbabilityMeasure T Q := hh
      _ = _ := congrArg (fun a : ℝ => 2 * a) (integral_congr_ae (by
          filter_upwards [hf j] with z hz
          exact congrArg (fun r : ℝ => r ^ 2) hz))
  -- Disjoint pairs give four zero covariance entries, independently of their full-vector integrands.
  have horth : (∫ w, M 0 w * M 1 w ∂Q) = 0 := by
    have hh := (brownianIntegralL2_difference_cross_provider hβ (p 0 1) (p 0 0) (p 1 1) (p 1 0) ⟨T, le_rfl⟩ ⟨T, le_rfl⟩ (f 0) (f 1)).2.2
    simp only [Matrix.one_apply, hcross, ite_false, sub_zero, zero_add, zero_mul] at hh
    exact (integral_congr_ae ((hrep 0).mul (hrep 1))).trans hh
  refine ⟨fun j => ⟨hMmem j, (hMmem j).integrable one_le_two, hMmean j⟩, ?_,
    (hMmem 0).integrable_mul (hMmem 1), horth⟩
  intro j
  have hm : MemLp (fun z => stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) 2
      (timeProbabilityMeasure T Q) := (Lp.memLp (f j).1).ae_eq (hf j)
  exact ⟨hm, hm.integrable_sq, (hMmem j).integrable_sq, hiso j⟩

/-- Stopped Itô for a coordinate difference, using specified full and stopped integral versions in the same filtration; [BI-4.5]. -/
theorem stopped_ito_difference_of_integrals {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Q : Measure Ω}
    (B : Iic T → Ω → EuclideanSpace ℝ ι) (hc : ∀ w, Continuous (fun u => B u w)) (U : Ω → C(Iic T, EuclideanSpace ℝ ι)) (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u))
    (hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T (driftCorrectedProcess B U) Q) (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (a : ℝ) (i j : ι) (hij : i ≠ j)
    (d : Ω → C(Iic T, ℝ)) (hd : ∀ w u, d w u = a + (B u w i - B u w j)) (H : ℝ≥0 → Ω → ℝ) (hH : ∀ u w, H u.1 w = deriv r (d w u)) (g f : elementaryIntegralDomain ℱ T Q)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T Q, g.1 z = H z.1 z.2) (K : ι → Iic T → Ω → ℝ) (hK : ∀ k, IsContinuousBrownianIntegral hβ k g (K k)) (σ τ : Ω → Iic T)
    (hσ : IsStoppingTime ℱ (fun w => ((σ w).1 : WithTop ℝ≥0))) (hτ : IsStoppingTime ℱ (fun w => ((τ w).1 : WithTop ℝ≥0))) (hστ : ∀ w, σ w ≤ τ w) (hf : ∀ᵐ z ∂timeProbabilityMeasure T Q,
      f.1 z = stoppedIntervalIntegrand H σ τ z.1 z.2)
    (I J : Iic T → Ω → ℝ) (hI : IsContinuousBrownianIntegral hβ i f I) (hJ : IsContinuousBrownianIntegral hβ j f J) :
    ∀ᵐ w ∂Q, r (d w (τ w)) - r (d w (σ w)) - (∫ v in Ioc (σ w) (τ w), deriv (deriv r) (d w v) ∂occupationTimeMeasure T) = (∫ v in Ioc (σ w) (τ w), deriv r (d w v) * (U w v i - U w v j)
        ∂occupationTimeMeasure T) + (I ⟨T, le_rfl⟩ w - J ⟨T, le_rfl⟩ w) := by
  classical
  let := hβ.probability
  let A := fun u w => ∫ v in Iic u, U w v ∂occupationTimeMeasure T
  let F := primitiveDifferenceC12 T r hr a i j
  let c := fun k => (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)
  have hA := integratedPotential_finiteVariation (P := Q) U hUa
  have hAa u : Measurable[ℱ u.1] (A u) := measurable_time_integral_of_continuous_adapted U hUa u
  have hX u w : driftCorrectedProcess B U u w + A u w = B u w := sub_add_cancel _ _
  obtain ⟨N, hN, hformula⟩ := ito_formula_provider hβ A hA hAa F
  have hgrad u w k : F.gradient u (B u w) (EuclideanSpace.single k 1) = c k * H u.1 w := by
    rw [primitiveDifferenceC12_gradient, ← hd, ← hH]
    simp only [PiLp.single_apply]
    dsimp only [c]
    simp only [eq_comm]
    ring
  have hmatch k : ∀ᵐ w ∂Q, ∀ u, N k u w = c k * K k u w := by
    have hscaled : IsContinuousBrownianIntegral hβ k (c k • g) (fun u w => c k * K k u w) := by
      simpa only [zero_smul, add_zero, zero_mul] using (hK k).linear_provider (hK k) (c k) 0
    have hrep : ∀ᵐ z ∂timeProbabilityMeasure T Q, ∀ hz : z.1 ≤ T, (c k • g).1 z = c k * H z.1 z.2 := by
      filter_upwards [hg, Lp.coeFn_smul (c k) g.1] with z hz he hzt
      change (c k • g.1) z = _
      rw [he, Pi.smul_apply, smul_eq_mul, hz]
    have hl := hscaled.isLocal (H := fun u w => c k * H u.1 w) hrep
    have hn := hN k
    change IsLocalBrownianIntegral hβ k (fun u w => F.gradient u (driftCorrectedProcess B U u w + A u w) (EuclideanSpace.single k 1)) (N k) at hn
    simp only [hX, hgrad] at hn
    exact hn.indistinguishable_provider hl
  -- Stopping the full integrals identifies the supplied masked versions.
  have hstop k (Z : Iic T → Ω → ℝ) (hZ : IsContinuousBrownianIntegral hβ k f Z) : ∀ᵐ w ∂Q, Z ⟨T, le_rfl⟩ w = K k (τ w) w - K k (σ w) w := by
    obtain ⟨f', Z', hf', hZ', he⟩ := (hK k).stopped_interval_provider σ τ hσ hτ hστ
    have hff : f' = f := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hf', hf, hg] with z hz hz' hg'
      rw [hz, hz']
      dsimp only [stoppedIntervalIntegrand]
      rw [hg']
    subst f'
    filter_upwards [hZ.indistinguishable_provider hZ', he] with w hw he
    rw [hw, he]
    exact congrArg₂ (fun s t : Iic T => K k s w - K k t w) (min_eq_right (show τ w ≤ (⟨T, le_rfl⟩ : Iic T) from (τ w).2)) (min_eq_right (show σ w ≤ (⟨T, le_rfl⟩ : Iic T) from (σ w).2))
  filter_upwards [hformula, ae_all_iff.mpr hmatch, hstop i I hI, hstop j J hJ] with w hw hn hi hj
  obtain ⟨hv, _, _, he⟩ := hw
  have hh := he (σ w) (τ w) (hστ w)
  have hxc : Continuous (fun u => driftCorrectedProcess B U u w + A u w) := (hc w).congr (fun u => (hX u w).symm)
  have hl := F.continuous_gradient.comp (continuous_id.prodMk hxc)
  have hs := stieltjes_time_cumulative_on (U w) ((U w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hv
    (fun u => F.gradient u (driftCorrectedProcess B U u w + A u w)) hl (Ioc (σ w) (τ w)) measurableSet_Ioc
  rw [hs] at hh
  simp only [hX] at hh
  have hvalue u : F.toFun (u.1 : ℝ) (B u w) = r (d w u) := by
    change r (a + (B u w i - B u w j)) = _
    rw [← hd]
  have hgen u : F.generator 1 u (B u w) = deriv (deriv r) (d w u) := by
    change (primitiveDifferenceC12 T r hr a i j).generator 1 u (B u w) = _
    rw [primitiveDifferenceC12_generator T r hr a i j hij, ← hd]
  have hdrift u : F.gradient u (B u w) (U w u) = deriv r (d w u) * (U w u i - U w u j) := by
    change (primitiveDifferenceC12 T r hr a i j).gradient u (B u w) (U w u) = _
    rw [primitiveDifferenceC12_gradient, ← hd]
  rw [hvalue, hvalue] at hh
  simp_rw [hgen, hdrift] at hh
  have hsum : (∑ k, (N k (τ w) w - N k (σ w) w)) = (K i (τ w) w - K i (σ w) w) - (K j (τ w) w - K j (σ w) w) := by
    simp_rw [hn]
    simp [c, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsum, ← hi, ← hj] at hh
  linarith only [hh]
/-- Stopped Itô with specified drift, corrected Brownian motion and masked
integral versions. Construct the full bounded integrals once, then identify
the supplied versions on the same event. This gives the integrability and
`J = A + M` step of [BI-4.5] before any moment calculation. -/
theorem stopped_ito_difference_of_bounded_integrand
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Q : Measure Ω}
    (B : Iic T → Ω → EuclideanSpace ℝ ι) (hc : ∀ w, Continuous (fun u => B u w))
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u))
    (hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T (driftCorrectedProcess B U) Q)
    (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (a : ℝ) (i j : ι) (hij : i ≠ j)
    (d : Ω → C(Iic T, ℝ)) (hd : ∀ w u, d w u = a + (B u w i - B u w j))
    (H : ℝ≥0 → Ω → ℝ) (hH : IsContinuousAdaptedOn ℱ T Q H)
    (hHnative : ∀ u w, H u.1 w = deriv r (d w u))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ u : Iic T, ∀ w, |H u.1 w| ≤ C)
    (σ τ : Ω → Iic T)
    (hσ : IsStoppingTime ℱ (fun w => ((σ w).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun w => ((τ w).1 : WithTop ℝ≥0)))
    (hστ : ∀ w, σ w ≤ τ w) (f : elementaryIntegralDomain ℱ T Q)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T Q, f.1 z = stoppedIntervalIntegrand H σ τ z.1 z.2)
    (I J : Iic T → Ω → ℝ)
    (hI : IsContinuousBrownianIntegral hβ i f I) (hJ : IsContinuousBrownianIntegral hβ j f J) :
    (∀ w, Integrable (fun v => deriv (deriv r) (d w v))
        ((occupationTimeMeasure T).restrict (Ioc (σ w) (τ w))) ∧
      Integrable (fun v => deriv r (d w v) * (U w v i - U w v j))
        ((occupationTimeMeasure T).restrict (Ioc (σ w) (τ w)))) ∧
    ∀ᵐ w ∂Q, r (d w (τ w)) - r (d w (σ w)) -
      (∫ v in Ioc (σ w) (τ w), deriv (deriv r) (d w v) ∂occupationTimeMeasure T) =
      (∫ v in Ioc (σ w) (τ w), deriv r (d w v) * (U w v i - U w v j)
        ∂occupationTimeMeasure T) + (I ⟨T, le_rfl⟩ w - J ⟨T, le_rfl⟩ w) := by
  classical
  let := hβ.probability
  obtain ⟨g, _, hg, _⟩ := exists_integral_of_bounded_continuous_adapted hβ i
    (fun u w => H u.1 w) hH.1 hH.2 C hC (Filter.Eventually.of_forall fun w u => hb u w)
  choose K hK using fun k => exists_continuousBrownianIntegral_provider hβ k g
  have hg' : ∀ᵐ z ∂timeProbabilityMeasure T Q, g.1 z = H z.1 z.2 := by
    filter_upwards [hg, ae_timeProbabilityMeasure_mem_Ioc T Q] with z hz ht
    exact hz ht.2
  refine ⟨?_, stopped_ito_difference_of_integrals B hc U hUa hβ r hr a i j hij d hd
    H hHnative g f hg' K hK σ τ hσ hτ hστ hf I J hI hJ⟩
  intro w
  refine ⟨stoppedItoFunctional_integrable_provider ⟨r, hr⟩ (d w) (σ w) ⟨τ w, hστ w⟩, ?_⟩
  exact stoppedDriftFunctional_integrable_provider ⟨r, hr⟩ (d w)
    ⟨fun v => U w v i - U w v j,
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (U w).continuous).sub
        ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).comp (U w).continuous)⟩
    (σ w) ⟨τ w, hστ w⟩

end PathLaws
end
