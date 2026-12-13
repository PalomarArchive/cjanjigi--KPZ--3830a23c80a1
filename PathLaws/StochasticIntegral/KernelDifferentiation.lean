module

public import PathLaws.StochasticIntegral.DeterministicKernel
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.PredictableL2On
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.IsC1DeterministicKernelOn
public import PathLaws.StochasticIntegral.Ito.TimeIntegrals
public import PathLaws.StochasticIntegral.ExplicitDensityAux

/-! Deterministic kernel differentiation for H, Lemma Yrep, equation
Ytildeeq, and the bounded-kernel stochastic Leibniz input of KH-E37. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StochasticIntegral.DeterministicKernel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}

/-- The bounded time triangle is compact; H, Ytildeeq, KH-E37. -/
theorem compact_triangle (a b : ℝ≥0) : IsCompact (deterministicKernelTriangle a b) := by
  have hc : IsClosed (deterministicKernelTriangle a b) :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  apply (isCompact_Icc : IsCompact (Icc ((a : ℝ), (a : ℝ)) ((b : ℝ), (b : ℝ)))).of_isClosed_subset hc
  intro z hz
  exact ⟨⟨hz.1.trans hz.2.1, hz.1⟩, ⟨hz.2.2, hz.2.1.trans hz.2.2⟩⟩

/-- A C¹ kernel and its deterministic derivative have one common bound
on the time triangle; H, Ytildeeq, KH-E37. -/
theorem c1_bound (a b : ℝ≥0) (K D : ℝ → ℝ → ℝ)
    (hK : is_c1_deterministic_kernel_on K D a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ deterministicKernelTriangle a b,
      |K z.1 z.2| ≤ C ∧ |D z.1 z.2| ≤ C := by
  -- Compactness bounds the kernel and derivative separately, then take their maximum.
  obtain ⟨C, hC⟩ := (compact_triangle a b).exists_bound_of_continuousOn hK.1
  obtain ⟨E, hE⟩ := (compact_triangle a b).exists_bound_of_continuousOn hK.2.1
  refine ⟨max 0 (max C E), le_max_left _ _, fun z hz => ?_⟩
  exact ⟨(hC z hz).trans ((le_max_left C E).trans (le_max_right _ _)),
    (hE z hz).trans ((le_max_right C E).trans (le_max_right _ _))⟩

/-- The deterministic kernel bound controls each section by the original
windowed integrand; H, Lemma Yrep, KH-E37. -/
theorem input_norm_le (a b t : Iic T) (ht : t ∈ Icc a b)
    (K : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hKC : ∀ z ∈ deterministicKernelTriangle a.1 b.1, |K z.1 z.2| ≤ C)
    (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ‖deterministicKernelInput K H a t s ω‖ ≤
      C * ‖deterministicKernelInput (fun _ _ => 1) H a b s ω‖ := by
  by_cases hs : a.1 < s ∧ s ≤ t.1
  · have hsb : a.1 < s ∧ s ≤ b.1 := ⟨hs.1, hs.2.trans ht.2⟩
    have htri : ((t.1 : ℝ), (s : ℝ)) ∈ deterministicKernelTriangle a.1 b.1 :=
      ⟨hs.1.le, hs.2, ht.2⟩
    simp only [deterministicKernelInput, hs, hsb, and_self, ite_true, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hKC _ htri) (norm_nonneg _)
  · simp only [deterministicKernelInput, hs, ite_false, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

/-- Every fixed kernel section belongs to the predictable L² domain under
the bounded-kernel hypothesis; H, Ytildeeq, KH-E37. -/
theorem memLp_input (a b t : Iic T) (ht : t ∈ Icc a b)
    (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 => K z.1.1 z.1.2))
    (C : ℝ) (hC : 0 ≤ C)
    (hKC : ∀ z ∈ deterministicKernelTriangle a.1 b.1, |K z.1 z.2| ≤ C)
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : predictable_l2_on H P a b) :
    MemLp (fun z : ℝ≥0 × Ω => deterministicKernelInput K H a t z.1 z.2) 2
      (timeProbabilityMeasure T P) := by
  have hm := (predictable_section a b t ht K hK H hH).mono (predictable_le_product ℱ)
  exact (hL2.norm.const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => input_norm_le a b t ht K C hC hKC H z.1 z.2)

/-- A bounded measurable deterministic kernel preserves the joint L²
condition, as required for stochastic Fubini in H, Ytildeeq, KH-E37. -/
theorem bounded_kernel_l2 [IsProbabilityMeasure P]
    (a b : Iic T) (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 => K z.1.1 z.1.2))
    (C : ℝ) (hC : 0 ≤ C)
    (hKC : ∀ z ∈ deterministicKernelTriangle a.1 b.1, |K z.1 z.2| ≤ C)
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : predictable_l2_on H P a b) : deterministic_kernel_l2 K H P a b := by
  classical
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let μ := (occupationTimeMeasure T).restrict (Ioc a b)
  let ν := timeProbabilityMeasure T P
  obtain ⟨k, hk, hkeq⟩ :=
    (MeasurableEmbedding.subtype_coe (compact_triangle a.1 b.1).measurableSet).exists_measurable_extend
      hK (fun _ => ⟨0⟩)
  let Q (z : Iic T × (ℝ≥0 × Ω)) := if z.2.1 ≤ z.1.1 then
    k ((z.1.1 : ℝ), (z.2.1 : ℝ)) *
      deterministicKernelInput (fun _ _ => 1) H a b z.2.1 z.2.2 else 0
  have hmQ : StronglyMeasurable Q := by
    have hkQ : Measurable (fun z : Iic T × (ℝ≥0 × Ω) =>
        k ((z.1.1 : ℝ), (z.2.1 : ℝ))) := hk.comp
      (measurable_fst.subtype_val.coe_nnreal_real.prodMk measurable_snd.fst.coe_nnreal_real)
    have hmH : Measurable (fun z : Iic T × (ℝ≥0 × Ω) =>
        deterministicKernelInput (fun _ _ => 1) H a b z.2.1 z.2.2) :=
      (hH.mono (predictable_le_product ℱ)).measurable.comp measurable_snd
    exact (Measurable.ite (measurableSet_le measurable_snd.fst measurable_fst.subtype_val)
      (hkQ.mul hmH) measurable_const).stronglyMeasurable
  have htime : ∀ᵐ z ∂μ.prod ν, z.1 ∈ Ioc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun _ => ht
  have heq : Q =ᵐ[μ.prod ν]
      fun z => deterministicKernelInput K H a z.1 z.2.1 z.2.2 := by
    filter_upwards [htime] with z hz
    by_cases hs : a.1 < z.2.1 ∧ z.2.1 ≤ z.1.1
    · have hsb : a.1 < z.2.1 ∧ z.2.1 ≤ b.1 := ⟨hs.1, hs.2.trans hz.2⟩
      have htri : ((z.1.1 : ℝ), (z.2.1 : ℝ)) ∈ deterministicKernelTriangle a.1 b.1 :=
        ⟨hs.1.le, hs.2, hz.2⟩
      have hkz := congrFun hkeq ⟨_, htri⟩
      simp only [Function.comp_apply] at hkz
      simp only [Q, hs.2, ite_true, deterministicKernelInput, hs, hsb, and_self, one_mul, hkz]
    · by_cases hst : z.2.1 ≤ z.1.1
      · have hna : ¬ a.1 < z.2.1 := fun ha => hs ⟨ha, hst⟩
        simp only [Q, hst, ite_true, deterministicKernelInput, hna, false_and, ite_false, mul_zero]
      · simp only [Q, hst, ite_false, deterministicKernelInput, and_false]
  have hm := hmQ.aestronglyMeasurable.congr heq
  have hb : ∀ᵐ z ∂μ.prod ν,
      ‖deterministicKernelInput K H a z.1 z.2.1 z.2.2‖ ≤
        C * ‖deterministicKernelInput (fun _ _ => 1) H a b z.2.1 z.2.2‖ := by
    filter_upwards [htime] with z hz
    exact input_norm_le a b z.1 ⟨hz.1.le, hz.2⟩ K C hC hKC H z.2.1 z.2.2
  exact ((hL2.comp_snd μ).norm.const_mul C).mono' hm hb

/-- Bounded kernels have domain-valued sections representing every
deterministic endpoint, with a joint L² bound; H, Ytildeeq, KH-E37. -/
theorem exists_all_domain_sections [IsProbabilityMeasure P]
    (a b : Iic T) (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 => K z.1.1 z.1.2))
    (C : ℝ) (hC : 0 ≤ C)
    (hKC : ∀ z ∈ deterministicKernelTriangle a.1 b.1, |K z.1 z.2| ≤ C)
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : predictable_l2_on H P a b) :
    ∃ F : Iic T → elementaryIntegralDomain ℱ T P,
      MemLp F 2 ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
      ∀ t ∈ Icc a b, (F t).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput K H a t z.1 z.2 := by
  classical
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  have hKL2 := bounded_kernel_l2 a b K hK C hC hKC H hH hL2
  obtain ⟨u, hui, hue⟩ := exists_domain_sections a b K hK H hH hKL2
  let F (t : Iic T) : elementaryIntegralDomain ℱ T P := if ht : t ∈ Icc a b then
    ⟨(memLp_input a b t ht K hK C hC hKC H hH hL2).toLp _,
      mem_elementaryIntegralDomain_of_predictable_provider _
        (predictable_section a b t ht K hK H hH)
        (memLp_input a b t ht K hK C hC hKC H hH hL2)⟩ else 0
  have hF (t : Iic T) (ht : t ∈ Icc a b) :
      (F t).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput K H a t z.1 z.2 := by
    simpa only [F, dite_eq_left ht] using
      (memLp_input a b t ht K hK C hC hKC H hH hL2).coeFn_toLp
  have hFu : F =ᵐ[(occupationTimeMeasure T).restrict (Ioc a b)] u := by
    filter_upwards [hue, ae_restrict_mem measurableSet_Ioc] with t ht htab
    exact Subtype.ext (Lp.ext ((hF t ⟨htab.1.le, htab.2⟩).trans ht.symm))
  have hFm := hui.aestronglyMeasurable.congr hFu.symm
  have hcoe := (elementaryIntegralDomain ℱ T P).subtypeL.continuous.comp_aestronglyMeasurable hFm
  have hFae : ∀ᵐ t ∂(occupationTimeMeasure T).restrict (Ioc a b),
      (F t).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput K H a t z.1 z.2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hF t ⟨ht.1.le, ht.2⟩
  have hm := memLp_section_family ((occupationTimeMeasure T).restrict (Ioc a b))
    (timeProbabilityMeasure T P)
    (fun t z => deterministicKernelInput K H a t z.1 z.2) hKL2
    (fun t => (F t).1) hcoe hFae
  refine ⟨F, ?_, hF⟩
  exact hm.of_le hFm (Eventually.of_forall fun _ => le_rfl)

private theorem transport_interval (s t : Iic T) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (s.1 : ℝ) (t.1 : ℝ)) volume) :
    Integrable (fun v : Iic T => g (v.1 : ℝ))
      ((occupationTimeMeasure T).restrict (Ioc s t)) ∧
    (∫ v in Ioc s t, g (v.1 : ℝ) ∂occupationTimeMeasure T) =
      ∫ r in Ioc (s.1 : ℝ) (t.1 : ℝ), g r := by
  let f (v : Iic T) := (v.1 : ℝ)
  have hf : MeasurableEmbedding f :=
    (NNReal.isClosedEmbedding_coe.comp isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hsub : Ioc (s.1 : ℝ) (t.1 : ℝ) ⊆ Icc 0 (T : ℝ) :=
    fun r hr => ⟨s.1.2.trans hr.1.le, hr.2.trans t.2⟩
  have hpre : f ⁻¹' Ioc (s.1 : ℝ) (t.1 : ℝ) = Ioc s t := rfl
  have hi : IntegrableOn g (Ioc (s.1 : ℝ) (t.1 : ℝ))
      ((occupationTimeMeasure T).map f) := by
    rw [OccupationExponential.map_occupationTimeMeasure, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
    exact hg.mono_set Ioc_subset_Icc_self
  have hleft := hf.integrableOn_map_iff.mp hi
  rw [hpre] at hleft
  have heq := hf.setIntegral_map (μ := occupationTimeMeasure T) g
    (Ioc (s.1 : ℝ) (t.1 : ℝ))
  rw [OccupationExponential.map_occupationTimeMeasure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub, hpre] at heq
  exact ⟨hleft, heq.symm⟩

/-- The derivative integrates to the increment of the deterministic
kernel, including triangle endpoints; H, Ytildeeq, KH-E37. -/
theorem kernel_primitive (a b s t : Iic T) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (K D : ℝ → ℝ → ℝ) (hK : is_c1_deterministic_kernel_on K D a.1 b.1) :
    Integrable (fun v : Iic T => D (v.1 : ℝ) (s.1 : ℝ))
      ((occupationTimeMeasure T).restrict (Ioc s t)) ∧
    (∫ v in Ioc s t, D (v.1 : ℝ) (s.1 : ℝ) ∂occupationTimeMeasure T) =
      K (t.1 : ℝ) (s.1 : ℝ) - K (s.1 : ℝ) (s.1 : ℝ) := by
  have hmap : MapsTo (fun r : ℝ => (r, (s.1 : ℝ)))
      (Icc (s.1 : ℝ) (t.1 : ℝ)) (deterministicKernelTriangle a.1 b.1) :=
    fun _ hr => ⟨hs.1, hr.1, hr.2.trans ht.2⟩
  have hcK : ContinuousOn (fun r : ℝ => K r (s.1 : ℝ))
      (Icc (s.1 : ℝ) (t.1 : ℝ)) :=
    hK.1.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hcD : ContinuousOn (fun r : ℝ => D r (s.1 : ℝ))
      (Icc (s.1 : ℝ) (t.1 : ℝ)) :=
    hK.2.1.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hd : ∀ r ∈ Ioo (s.1 : ℝ) (t.1 : ℝ), HasDerivAt (fun v => K v (s.1 : ℝ))
      (D r (s.1 : ℝ)) r := by
    intro r hr
    exact (hK.2.2 (s.1 : ℝ) hs r ⟨hr.1.le, hr.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
  obtain ⟨hi, heq⟩ := transport_interval s t (fun r => D r (s.1 : ℝ)) hcD.integrableOn_Icc
  refine ⟨hi, heq.trans ?_⟩
  rw [← intervalIntegral.integral_of_le (show (s.1 : ℝ) ≤ (t.1 : ℝ) from ht.1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcK hd
    (hcD.intervalIntegrable_of_Icc ht.1)

/-- Integrating the derivative kernel gives the kernel minus its diagonal
boundary term at each integrand point; H, Ytildeeq, KH-E37. -/
theorem input_primitive (a b t : Iic T) (ht : t ∈ Icc a b)
    (K D : ℝ → ℝ → ℝ) (hK : is_c1_deterministic_kernel_on K D a.1 b.1)
    (H : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    Integrable (fun v => deterministicKernelInput D H a v s ω)
      ((occupationTimeMeasure T).restrict (Ioc a t)) ∧
    deterministicKernelInput K H a t s ω =
      deterministicKernelInput (fun _ r => K r r) H a t s ω +
        ∫ v in Ioc a t, deterministicKernelInput D H a v s ω ∂occupationTimeMeasure T := by
  classical
  by_cases hs : a.1 < s ∧ s ≤ t.1
  · let u : Iic T := ⟨s, hs.2.trans t.2⟩
    have hu : u ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hut : t ∈ Icc u b := ⟨hs.2, ht.2⟩
    obtain ⟨hi, he⟩ := kernel_primitive a b u t hu hut K D hK
    have hset : Ici u ∩ Ioc a t = Icc u t := by
      ext v
      constructor
      · rintro ⟨huv, _, hvt⟩
        exact ⟨huv, hvt⟩
      · rintro ⟨huv, hvt⟩
        exact ⟨huv, hs.1.trans_le huv, hvt⟩
    have hraw : (fun v => deterministicKernelInput D H a v s ω) =
        (Ici u).indicator (fun v : Iic T => D (v.1 : ℝ) (s : ℝ) * H s ω) := by
      funext v
      simp only [deterministicKernelInput, hs.1, true_and, Set.indicator_apply,
        Set.mem_Ici]
      rfl
    have hmeasure : ((occupationTimeMeasure T).restrict (Ioc a t)).restrict (Ici u) =
        (occupationTimeMeasure T).restrict (Ioc u t) := by
      rw [Measure.restrict_restrict measurableSet_Ici, hset, ← restrict_Ioc_eq_restrict_Icc]
    rw [hraw]
    refine ⟨(integrable_indicator_iff measurableSet_Ici).mpr ?_, ?_⟩
    · change Integrable _ (((occupationTimeMeasure T).restrict (Ioc a t)).restrict (Ici u))
      rw [hmeasure]
      exact hi.mul_const _
    · rw [integral_indicator measurableSet_Ici]
      change deterministicKernelInput K H a t s ω =
        deterministicKernelInput (fun _ r => K r r) H a t s ω +
          ∫ v, D (v.1 : ℝ) (s : ℝ) * H s ω
            ∂((occupationTimeMeasure T).restrict (Ioc a t)).restrict (Ici u)
      rw [hmeasure, integral_mul_const, he]
      simp only [deterministicKernelInput, hs, and_self, ite_true]
      ring
  · have hz : (fun v => deterministicKernelInput D H a v s ω) =ᵐ[
        (occupationTimeMeasure T).restrict (Ioc a t)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact ite_eq_right (fun h => hs ⟨h.1, h.2.trans hv.2⟩)
    refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
    rw [integral_congr_ae hz, integral_zero]
    simp only [deterministicKernelInput, hs, ite_false, add_zero]

private theorem cumulative_interval (a b : Iic T) (f : Iic T → ℝ)
    (hf : Integrable f ((occupationTimeMeasure T).restrict (Ioc a b))) :
    ContinuousOn (fun t => ∫ v in Ioc a t, f v ∂occupationTimeMeasure T) (Icc a b) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Integrable f ((occupationTimeMeasure T).restrict (Ioc s t)) ∧
      (∫ v in Ioc a t, f v ∂occupationTimeMeasure T) -
        (∫ v in Ioc a s, f v ∂occupationTimeMeasure T) =
          ∫ v in Ioc s t, f v ∂occupationTimeMeasure T := by
  have hfOn : IntegrableOn f (Ioc a b) (occupationTimeMeasure T) := hf
  have hc := continuous_time_cumulative_of_integrable ((Ioc a b).indicator f)
    (hfOn.integrable_indicator measurableSet_Ioc)
  have he (t : Iic T) (ht : t ∈ Icc a b) :
      (∫ v in Iic t, (Ioc a b).indicator f v ∂occupationTimeMeasure T) =
        ∫ v in Ioc a t, f v ∂occupationTimeMeasure T := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hset : Ioc a b ∩ Iic t = Ioc a t := by
      ext v
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hset]
  refine ⟨hc.continuousOn.congr (fun t ht => (he t ht).symm), fun s hs t ht => ?_⟩
  have hsub : Ioc s t ⊆ Ioc a b := Ioc_subset_Ioc hs.1 ht.2
  have hit := hfOn.mono_set (Ioc_subset_Ioc_right ht.2)
  refine ⟨hfOn.mono_set hsub, ?_⟩
  rw [← setIntegral_sdiff measurableSet_Ioc hit (Ioc_subset_Ioc_right ht.1)]
  have hset : Ioc a t \ Ioc a s = Ioc s t := by
    ext v
    simp only [Set.mem_sdiff, mem_Ioc, not_and, not_le]
    constructor
    · rintro ⟨hva, hvt⟩
      exact ⟨hvt hva.1, hva.2⟩
    · intro hv
      exact ⟨⟨hs.1.trans_lt hv.1, hv.2⟩, fun _ => hv.1⟩
  rw [hset]

/-- The deterministic kernel stochastic Leibniz rule, with its boundary
integral and one common pathwise event; H, Ytildeeq, KH-E37 and
Øksendal, equation (6.2.25). -/
theorem deterministic_kernel_stochastic_leibniz_core
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {A : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ A T B P) (i : ι)
    (a b : Set.Iic T) (hab : a ≤ b) (K D : ℝ → ℝ → ℝ)
    (hK : is_c1_deterministic_kernel_on K D a.1 b.1)
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : predictable_l2_on H P a b) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ deterministicKernelTriangle a.1 b.1,
      |K z.1 z.2| ≤ C ∧ |D z.1 z.2| ≤ C) ∧
    deterministic_kernel_l2 K H P a b ∧
    deterministic_kernel_l2 D H P a b ∧
    ∃ (F G : Set.Iic T → elementaryIntegralDomain ℱ T P)
      (g : elementaryIntegralDomain ℱ T P)
      (X J R : Set.Iic T → Ω → ℝ),
      (∀ t ∈ Set.Icc a b,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t).1 z = deterministicKernelInput K H a t z.1 z.2) ∧
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (G t).1 z = deterministicKernelInput D H a t z.1 z.2)) ∧
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.1 z = deterministicKernelInput (fun _ s => K s s) H a b z.1 z.2) ∧
      IsContinuousBrownianIntegral hB i g J ∧
      (∀ t ∈ Set.Icc a b,
        X t =ᵐ[P] (brownianIntegralL2 hB i t (F t) : Ω → ℝ) ∧
        R t =ᵐ[P] (brownianIntegralL2 hB i t (G t) : Ω → ℝ)) ∧
      MemLp (fun z : Set.Iic T × Ω => R z.1 z.2) 2
        (((occupationTimeMeasure T).restrict (Set.Ioc a b)).prod P) ∧
      ∀ᵐ ω ∂P,
        ContinuousOn (fun t => X t ω) (Set.Icc a b) ∧
        Integrable (fun v => R v ω)
          ((occupationTimeMeasure T).restrict (Set.Ioc a b)) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc s b,
          Integrable (fun v => R v ω)
            ((occupationTimeMeasure T).restrict (Set.Ioc s t)) ∧
          X t ω - X s ω = J t ω - J s ω +
            ∫ v in Set.Ioc s t, R v ω ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let : IsClosed (elementaryIntegralDomain ℱ T P :
      Set (Lp ℝ 2 (timeProbabilityMeasure T P))) := isClosed_elementaryIntegralDomain_provider
  let μ := (occupationTimeMeasure T).restrict (Ioc a b)
  let L := brownianIntegralL2 hB i ⟨T, le_rfl⟩
  -- Compactness gives the common kernel bound and both joint L² inputs.
  obtain ⟨C, hC, hCD⟩ := c1_bound a.1 b.1 K D hK
  have hmK := hK.1.domRestrict.measurable
  have hmD := hK.2.1.domRestrict.measurable
  have hKC := fun z hz => (hCD z hz).1
  have hDC := fun z hz => (hCD z hz).2
  have hK2 := bounded_kernel_l2 a b K hmK C hC hKC H hH hL2
  have hD2 := bounded_kernel_l2 a b D hmD C hC hDC H hH hL2
  obtain ⟨F, _, hF⟩ := exists_all_domain_sections a b K hmK C hC hKC H hH hL2
  obtain ⟨G, hG2, hG⟩ := exists_all_domain_sections a b D hmD C hC hDC H hH hL2
  -- The diagonal kernel supplies the boundary Brownian integral.
  have hdiag : Continuous (fun z : deterministicKernelTriangle a.1 b.1 =>
      K z.1.2 z.1.2) := hK.1.comp_continuous
    (continuous_subtype_val.snd.prodMk continuous_subtype_val.snd)
    (fun z => ⟨z.2.1, le_rfl, z.2.2.1.trans z.2.2.2⟩)
  have hdiagC : ∀ z ∈ deterministicKernelTriangle a.1 b.1, |K z.2 z.2| ≤ C :=
    fun z hz => hKC (z.2, z.2) ⟨hz.1, le_rfl, hz.2.1.trans hz.2.2⟩
  obtain ⟨Q, _, hQ⟩ := exists_all_domain_sections a b (fun _ s => K s s)
    hdiag.measurable C hC hdiagC H hH hL2
  obtain ⟨J, hJ⟩ := exists_continuousBrownianIntegral_provider hB i (Q b)
  -- The derivative-kernel integrals have a jointly L² version at all fixed times.
  obtain ⟨R, hR2, hR⟩ := exists_all_parameterized_image μ P L G hG2
  let X (t : Iic T) (ω : Ω) := J t ω +
    ∫ v in Ioc a t, R v ω ∂occupationTimeMeasure T
  have hsupported (k : ℝ → ℝ → ℝ) (U : Iic T → elementaryIntegralDomain ℱ T P)
      (hU : ∀ t ∈ Icc a b, (U t).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput k H a t z.1 z.2) (t : Iic T) (ht : t ∈ Icc a b) :
      L (U t) = brownianIntegralL2 hB i t (U t) := by
    apply integral_supported hB i t
    filter_upwards [hU t ht] with z hz
    intro hzt
    rw [hz]
    exact ite_eq_right (fun h => (not_le_of_gt hzt) h.2)
  have hfixed (t : Iic T) (ht : t ∈ Icc a b) :
      X t =ᵐ[P] (brownianIntegralL2 hB i t (F t) : Ω → ℝ) := by
    let ν := (occupationTimeMeasure T).restrict (Ioc a t)
    have hνμ : ν ≤ μ := Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have hGi : Integrable G ν := (hG2.integrable (by norm_num)).mono_measure hνμ
    have hGrep : ∀ᵐ v ∂ν, (G v).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput D H a v z.1 z.2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hG v ⟨hv.1.le, hv.2.trans ht.2⟩
    have hprim := domain_integral_representation ν G hGi
      (fun v z => deterministicKernelInput D H a v z.1 z.2)
      ((hD2.integrable (by norm_num)).mono_measure (Measure.prod_mono hνμ le_rfl)) hGrep
    -- Deterministic FTC identifies the input before stochastic integration.
    have hinput : F t = Q t + ∫ v, G v ∂ν := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hF t ht, hQ t ht, hprim,
        Lp.coeFn_add (Q t).1 (∫ v, G v ∂ν).1] with z hFz hQz hgz hadd
      change (F t).1 z = ((Q t).1 + (∫ v, G v ∂ν).1) z
      rw [hadd, Pi.add_apply, hFz, hQz, hgz.2]
      exact (input_primitive a b t ht K D hK H z.1 z.2).2
    have hprefix : ∀ᵐ z ∂timeProbabilityMeasure T P,
        (Q t).1 z = if z.1 ≤ t.1 then (Q b).1 z else 0 := by
      filter_upwards [hQ t ht, hQ b ⟨hab, le_rfl⟩] with z htz hbz
      rw [htz, hbz]
      by_cases hzt : z.1 ≤ t.1
      · have hzb := hzt.trans ht.2
        simp only [deterministicKernelInput, hzt, hzb, and_true, ite_true]
      · simp only [deterministicKernelInput, hzt, and_false, ite_false]
    have hJt := integral_prefix hJ t (Q t) hprefix
    -- Stochastic Fubini identifies the derivative drift at this fixed endpoint.
    obtain ⟨_, hpoint⟩ := GaussianAnalysis.GaussianSobolev.coeFn_integral_L2_sections P ν
      R ((hR2.integrable (by norm_num)).mono_measure (Measure.prod_mono hνμ le_rfl))
      (fun v => L (G v)) (L.integrable_comp hGi)
      (Eventually.of_forall fun v => (hR v).symm)
    have hcomm := L.integral_comp_comm hGi
    change (∫ v, L (G v) ∂ν) = L (∫ v, G v ∂ν) at hcomm
    rw [hcomm] at hpoint
    have hsum : L (F t) = L (Q t) + L (∫ v, G v ∂ν) := by rw [hinput, map_add]
    have hXt : X t =ᵐ[P] (L (F t) : Ω → ℝ) := by
      filter_upwards [hJt, hpoint, Lp.coeFn_add (L (Q t)) (L (∫ v, G v ∂ν))]
        with ω hJω hRω hadd
      change J t ω + (∫ v, R v ω ∂ν) = L (F t) ω
      rw [hsum, hadd, Pi.add_apply, hJω, hRω]
    simpa only [hsupported K F hF t ht] using hXt
  refine ⟨⟨C, hC, hCD⟩, hK2, hD2, F, G, Q b, X, J, R,
    fun t ht => ⟨hF t ht, hG t ht⟩, hQ b ⟨hab, le_rfl⟩, hJ,
    fun t ht => ⟨hfixed t ht, ?_⟩, hR2, ?_⟩
  · simpa only [hsupported D G hG t ht] using hR t
  -- Absolute time integrability makes the drift continuous on one event;
  -- all subinterval identities then hold on that same event.
  · filter_upwards [hJ.2.1, (hR2.integrable (by norm_num)).prod_left_ae]
      with ω hJω hRω
    obtain ⟨hc, hinc⟩ := cumulative_interval a b (fun v => R v ω) hRω
    refine ⟨hJω.continuousOn.add hc, hRω, fun s hs t ht => ?_⟩
    obtain ⟨hi, he⟩ := hinc s hs t ht
    refine ⟨hi, ?_⟩
    change (J t ω + _) - (J s ω + _) = _
    calc
      _ = J t ω - J s ω +
          ((∫ v in Ioc a t, R v ω ∂occupationTimeMeasure T) -
            ∫ v in Ioc a s, R v ω ∂occupationTimeMeasure T) := by ring
      _ = _ := by rw [he]

end PathLaws.StochasticIntegral.DeterministicKernel

end
