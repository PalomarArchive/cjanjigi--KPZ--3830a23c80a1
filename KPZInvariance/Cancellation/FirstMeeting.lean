module

public import KPZInvariance.Cancellation.FirstMeetingAux
public import KPZInvariance.Mollified.PolymerLawIntegrals
public import PathLaws.Measure.InvariantIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

private theorem ae_time_ne_measurable_stop {A : Type*} [MeasurableSpace A]
    (T : ℝ≥0) (μ : Measure A) [SFinite μ] (σ : A → ℝ≥0) (hσ : Measurable σ) :
    ∀ᵐ z ∂PathLaws.timeProbabilityMeasure T μ, z.1 ≠ σ z.2 := by
  let m := (volume.restrict (Icc (0 : ℝ) (T : ℝ))).map Real.toNNReal
  have hm (a : ℝ≥0) : ∀ᵐ t ∂m, t ≠ a := by
    apply (ae_map_iff (by fun_prop) (measurableSet_singleton a).compl).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (a : ℝ))] with r hr hne
    intro he
    have hc := congrArg (fun t : ℝ≥0 => (t : ℝ)) he
    rw [Real.coe_toNNReal r hr.1] at hc
    exact hne hc
  have hp : MeasurableSet {z : ℝ≥0 × A | z.1 ≠ σ z.2} :=
    (measurableSet_eq_fun measurable_fst (hσ.comp measurable_snd)).compl
  exact (Measure.ae_prod_iff_ae_ae hp).mpr
    ((Measure.ae_ae_comm hp).mpr (Filter.Eventually.of_forall fun a => hm (σ a)))

/-- Stopped Brownian identification and the isometry give J0,σ = 0 under
the independent reference law; [BI-4.1]. This is an almost-sure assertion,
not a deterministic assertion about all continuous paths. -/
theorem preEntryJ_eq_zero_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    ∀ᵐ p ∂referencePairLaw ν T x,
      pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨supportEntryStop φ ε p, (supportEntryStop φ ε p).1.2⟩ = 0 := by
  let μ := Measure.pi (fun _ : Fin 2 => ν.1.toMeasure)
  let q := fun w => pairOnReal (PathLaws.translatedVectorPathOn T x w)
  let D := fun w => pathDifference (q w).1 (q w).2
  let σ := fun w => supportEntryStop φ ε (q w)
  let ℱ := PathLaws.brownianVectorNaturalFiltration (ι := Fin 2)
  have hB := PathLaws.isBrownianVectorOn_pi_provider
    (fun _ : Fin 2 => ν.1) (fun _ => ν.2) T
  have hD : PathLaws.IsBrownianVectorOn ℱ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (fun u w => WithLp.toLp 2 (fun _ : Fin 1 => D w u - (x 1 - x 0))) μ := by
    have heq : (fun u w => WithLp.toLp 2 (fun _ : Fin 1 => D w u - (x 1 - x 0))) =
        PathLaws.brownianCoordinateDifference
          (fun u w => PathLaws.brownianVectorEval u.1 w) (0 : Fin 2) 1 := by
      funext u w
      apply congrArg (WithLp.toLp 2)
      funext i
      change (x 1 + w 1 u.1 - (x 0 + w 0 u.1)) - (x 1 - x 0) = w 1 u.1 - w 0 u.1
      ring
    rw [heq]
    simpa only [two_smul] using hB.difference_provider 0 1 (by decide)
  have hσ := (firstMeeting_stoppingTimes_provider φ ε T x).1
  have h0 : IsStoppingTime ℱ (fun _ : Fin 2 → C(ℝ≥0, ℝ) => ((0 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const ℱ 0
  -- Identify the literal stopped J with its closed-domain Brownian integral.
  obtain ⟨f, hf, hJ⟩ := pathFunctionalJ_stopped_brownian_provider φ ε D (x 1 - x 0) hD
    (fun _ => ⟨0, T.2⟩) σ h0 hσ (fun w => show (0 : ℝ≥0) ≤ (σ w).1 from zero_le)
  have ms : Measurable (fun w => (σ w).1) := by
    have hm := hσ.measurable'.untopD 0
    dsimp only [WithTop.untopD_coe] at hm
    exact hm
  have hzero : (f.1 : ℝ≥0 × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ) =ᵐ[
      PathLaws.timeProbabilityMeasure T μ] 0 := by
    -- Before entry the covariance vanishes; the random endpoint has zero time mass.
    filter_upwards [hf, ae_time_ne_measurable_stop T μ (fun w => (σ w).1) ms,
      PathLaws.ae_timeProbabilityMeasure_mem_Ioc T μ] with z hfz hne ht
    rw [hfz, dite_eq_left ht.2]
    split_ifs with hm
    · exact (covariance_before_supportEntry_provider φ ε (q z.2)).1
        ⟨z.1, ht.2⟩ (show (⟨z.1, ht.2⟩ : Iic T) < supportEntryStop φ ε (q z.2) from
          (show z.1 < (σ z.2).1 from lt_of_le_of_ne hm.2 hne))
    · rfl
  have hf0 : f = 0 := by
    apply Subtype.ext
    exact Lp.ext (hzero.trans (Lp.coeFn_zero _ _ _).symm)
  rw [hf0, map_zero] at hJ
  have hJ0 := hJ.trans (Lp.coeFn_zero _ _ _)
  rw [← map_translatedPair T ν x]
  exact (ae_map_iff (measurable_translatedPair T x).aemeasurable
    (measurableSet_eq_fun (measurable_preEntryJ φ ε T) measurable_const)).mpr hJ0

/-- Identical starts give N = 0, as asserted in [BI-4.1]. The exact
initial-hit conventions give σ = τ = 0 on the reference pair law. -/
theorem firstMeetingNumerator_eq_zero_of_equal_starts_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω}
    (S : Setting P) (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : Fin 2 → ℝ) (hx : x 0 = x 1)
    (ω : firstMeetingDomain S b φ ε s T ν x) :
    firstMeetingNumerator S b φ ε s T ν x ω = 0 := by
  let t : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.2⟩
  -- Each reference path starts at its prescribed point.
  have hi (i : Fin 2) : ∀ᵐ X ∂referencePathLaw ν T (x i), X t = x i :=
    referencePathLaw_start_ae ν T (x i)
  have : IsProbabilityMeasure (referencePathLaw ν T (x 1)) := by
    unfold referencePathLaw
    infer_instance
  have hp : ∀ᵐ p ∂referencePairLaw ν T x, p.1 t = x 0 ∧ p.2 t = x 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_fst)
        measurable_const).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_snd)
          measurable_const))).mpr
    exact (hi 0).mono fun X hX => (hi 1).mono fun Y hY => ⟨hX, hY⟩
  have hJ : ∀ᵐ p ∂referencePairLaw ν T x, preMeetingJ φ ε p = 0 := by
    filter_upwards [hp] with p hp
    have hz : pathDifference p.1 p.2 ⟨0, T.2⟩ = 0 := by
      change p.2 t - p.1 t = 0
      rw [hp.1, hp.2, hx, sub_self]
    obtain ⟨hs, ht⟩ := (firstMeetingStop_characterization_provider φ ε p).2.2.2 hz
    have he : firstMeetingStop p = supportEntryStop φ ε p := Subtype.ext (ht.trans hs.symm)
    change pathFunctionalJ φ ε _ _ _ = 0
    have hb : (⟨firstMeetingStop p, supportEntryStop_le_firstMeetingStop φ ε p⟩ :
        {v : Iic T // supportEntryStop φ ε p ≤ v}) = ⟨supportEntryStop φ ε p, le_rfl⟩ :=
      Subtype.ext he
    rw [hb]
    exact pathFunctionalJ_self_provider φ ε _ _
  unfold firstMeetingNumerator
  calc
    _ = ∫ _p, (0 : ℝ) ∂referencePairLaw ν T x := integral_congr_ae (hJ.mono fun p hp => by rw [hp, mul_zero])
    _ = 0 := integral_zero _ _

/-- Joint measurability and invariance of the product weight in [BI-4.1].
The common-environment equality is only after product Fubini, rather than
samplewise linearity for all Hilbert tests. No invariance is assumed. -/
theorem pairPathWeight_meetingSwapPair_ae_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    Measurable (fun z : Ω ×
      (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      pairPathWeight S b φ ε s T z.2 z.1) ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂referencePairLaw ν T x,
      pairPathWeight S b φ ε s T (meetingSwapPair p) ω =
        pairPathWeight S b φ ε s T p ω := by
  have hw := pathWeight_joint_provider P S b φ ε s T
  have ms := (measurePreserving_meetingSwapPair_provider T ν x).measurable
  have : IsProbabilityMeasure (referencePairLaw ν T x) := by
    unfold referencePairLaw referencePathLaw
    infer_instance
  let X := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) => ![p.1, p.2]
  let Y := fun p => X (meetingSwapPair p)
  have mX (i : Fin 2) : Measurable (fun p => X p i) := by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have mY (i : Fin 2) : Measurable (fun p => Y p i) := (mX i).comp ms
  have hX := (path_pairing_sum_eq_ae_provider P S b φ ε s T (referencePairLaw ν T x) 2 X mX).2
  have hY := (path_pairing_sum_eq_ae_provider P S b φ ε s T (referencePairLaw ν T x) 2 Y mY).2
  refine ⟨?_, ?_⟩
  · let f₁ := fun z : Ω × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) => (z.2.1, z.1)
    let f₂ := fun z : Ω × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) => (z.2.2, z.1)
    have m₁ : Measurable f₁ := (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have m₂ : Measurable f₂ := (measurable_snd.comp measurable_snd).prodMk measurable_fst
    have hm := (hw.2.2.2.1.comp m₁).mul (hw.2.2.2.1.comp m₂)
    convert hm using 1
    rfl
  · -- Gaussian linearity is asserted on the product, followed by environment-first Fubini.
    filter_upwards [hX, hY] with ω hXω hYω
    filter_upwards [hXω, hYω] with p hpX hpY
    have hk : (∑ i : Fin 2, pathKernel φ ε s T (Y p i)) =
        ∑ i : Fin 2, pathKernel φ ε s T (X p i) := by
      simp only [Fin.sum_univ_two]
      exact meetingSwapPair_kernel_sum φ ε s T p
    have hr := hpY.symm.trans ((congrArg
      (fun k => GaussianAnalysis.basisSeriesRepresentative b S.W k ω) hk).trans hpX)
    have hreps :
        GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T (meetingSwapPair p).1) ω +
          GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T (meetingSwapPair p).2) ω =
        GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T p.1) ω +
          GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T p.2) ω := by
      simp only [Fin.sum_univ_two] at hr
      exact hr
    have hform (a : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
        pairPathWeight S b φ ε s T a ω = Real.exp
          ((GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T a.1) ω +
            GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T a.2) ω) -
            (T : ℝ) * φ.covariance ε 0 +
            (mollifiedHeight φ ε (S.B ω) (a.1 ⟨T, T.2, le_rfl⟩) +
              mollifiedHeight φ ε (S.B ω) (a.2 ⟨T, T.2, le_rfl⟩))) := by
      unfold pairPathWeight
      rw [pathWeight, pathWeight, (hw.2.2.2.2 a.1 ω).2.2, (hw.2.2.2.2 a.2 ω).2.2,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    -- Terminal rewards are another common observable of the exchanged positions.
    rw [hform, hform, hreps, meetingSwapPair_observable_sum p
      (mollifiedHeight φ ε (S.B ω)) ⟨T, T.2, le_rfl⟩]

/-- The two partitions are positive finite and N's defining integrand is
integrable almost surely, proved from K3's fixed-scale moments; [BI-4.1].
The measure-preserving inclusion identifies pullback expectations with
the original environment expectations used in [BI-4.4] and [BI-4.8]. -/
theorem firstMeetingDomain_ae_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    MeasurableSet (firstMeetingDomain S b φ ε s T ν x) ∧
    (∀ᵐ ω ∂P, ω ∈ firstMeetingDomain S b φ ε s T ν x) ∧
    IsProbabilityMeasure
      (P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)) ∧
    MeasurePreserving (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
      (P.comap Subtype.val) P := by
  have hd := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2
  have : IsProbabilityMeasure (referencePathLaw ν T (x 1)) := by
    unfold referencePathLaw
    infer_instance
  have heq : firstMeetingDomain S b φ ε s T ν x =
      ⋂ i : Fin 2, polymerDomain S b φ ε s T ν (x i) := by
    ext ω
    simp only [mem_iInter]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have h₁ := (polymerLaw_probability_provider P S b φ ε s T ν (x 0) ⟨ω, h 0⟩).1
      have h₂ := (polymerLaw_probability_provider P S b φ ε s T ν (x 1) ⟨ω, h 1⟩).1
      have hw : Integrable (fun p => pairPathWeight S b φ ε s T p ω)
          (referencePairLaw ν T x) := h₁.mul_prod h₂
      exact hw.mul_bdd (preMeetingJ_measurable_provider φ ε T).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]
          exact pathFunctionalJ_abs_le_provider φ ε _ _ _)
  have hm : MeasurableSet (firstMeetingDomain S b φ ε s T ν x) := by
    rw [heq]
    exact MeasurableSet.iInter fun i => (hd (x i)).1
  have ha : ∀ᵐ ω ∂P, ω ∈ firstMeetingDomain S b φ ε s T ν x := by
    rw [heq]
    exact (ae_all_iff.mpr fun i => (hd (x i)).2.1).mono fun ω hω => mem_iInter.mpr hω
  refine ⟨hm, ha, (MeasurableEmbedding.subtype_coe hm).isProbabilityMeasure_comap ?_, ?_⟩
  · simpa only [Subtype.range_coe] using ha
  · refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hm, Measure.restrict_eq_self_of_ae_mem ha]

private theorem bounded_pairFunctional_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ)
    (F : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (mF : Measurable F) (C : ℝ) (hF : ∀ p, ‖F p‖ ≤ C) :
    MemLp (fun z => pairPathWeight S b φ ε s T z.2 z.1 * F z.2) 2
      (P.prod (referencePairLaw ν T x)) := by
  have hprob (i : Fin 2) : IsProbabilityMeasure (referencePathLaw ν T (x i)) := by
    unfold referencePathLaw
    infer_instance
  let ρ := referencePairLaw ν T x
  have mp₁ : MeasurePreserving
      (fun z : Ω × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) => (z.2.1, z.1))
      (P.prod ρ) ((referencePathLaw ν T (x 0)).prod P) :=
    Measure.measurePreserving_swap.comp ((MeasurePreserving.id P).prod measurePreserving_fst)
  have mp₂ : MeasurePreserving
      (fun z : Ω × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) => (z.2.2, z.1))
      (P.prod ρ) ((referencePathLaw ν T (x 1)).prod P) :=
    Measure.measurePreserving_swap.comp ((MeasurePreserving.id P).prod measurePreserving_snd)
  have h₁ := mp₁.integrable_comp_of_integrable
    (pathWeight_annealed_moment P S b φ ε hε s T hT ν (x 0) 4).1
  have h₂ := mp₂.integrable_comp_of_integrable
    (pathWeight_annealed_moment P S b φ ε hε s T hT ν (x 1) 4).1
  simp only [Function.comp_def, Real.rpow_ofNat] at h₁ h₂
  have mW := (pairPathWeight_meetingSwapPair_ae_provider P S b φ ε s T ν x).1
  have hsq : Integrable (fun z => pairPathWeight S b φ ε s T z.2 z.1 ^ 2) (P.prod ρ) := by
    apply (h₁.add h₂).mono' (mW.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [pairPathWeight, Pi.add_apply]
    nlinarith only [sq_nonneg (pathWeight S b φ ε s T z.2.1 z.1 ^ 2 -
      pathWeight S b φ ε s T z.2.2 z.1 ^ 2),
      sq_nonneg (pathWeight S b φ ε s T z.2.1 z.1 * pathWeight S b φ ε s T z.2.2 z.1)]
  have hW := (memLp_two_iff_integrable_sq mW.aestronglyMeasurable).mpr hsq
  exact hW.of_le_mul (mW.mul (mF.comp measurable_snd)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hF z.2) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The weighted post-meeting integral vanishes in almost every common
environment; [BI-4.1]. Absolute joint integrability is a conclusion. -/
theorem postMeeting_cancellation_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    Integrable (fun z => pairPathWeight S b φ ε s T z.2 z.1 * postMeetingJ φ ε z.2)
      (P.prod (referencePairLaw ν T x)) ∧
    ∀ᵐ ω ∂P,
      Integrable (fun p => pairPathWeight S b φ ε s T p ω * postMeetingJ φ ε p)
        (referencePairLaw ν T x) ∧
      (∫ p, pairPathWeight S b φ ε s T p ω * postMeetingJ φ ε p
        ∂referencePairLaw ν T x) = 0 := by
  have mJ := measurable_postMeetingJ φ ε T
  have hmem := bounded_pairFunctional_memLp P S b φ ε hε s T hT ν x
    (postMeetingJ φ ε) mJ (1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε)
    (fun p => by rw [Real.norm_eq_abs]; exact pathFunctionalJ_abs_le_provider φ ε _ _ _)
  have : IsProbabilityMeasure (referencePairLaw ν T x) := by
    unfold referencePairLaw referencePathLaw
    infer_instance
  have hi := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hw := (pairPathWeight_meetingSwapPair_ae_provider P S b φ ε s T ν x).2
  have hmp := measurePreserving_meetingSwapPair_provider T ν x
  refine ⟨hi, ?_⟩
  filter_upwards [hi.prod_right_ae, hw] with ω hiω hwω
  refine ⟨hiω, ?_⟩
  let f := fun p => pairPathWeight S b φ ε s T p ω * postMeetingJ φ ε p
  -- Law preservation and suffix oddness cancel the weighted integral.
  exact PathLaws.integral_eq_zero_of_measurePreserving_neg hmp hiω
    (hwω.mono fun p hp => by
      dsimp only [f]
      rw [hp, postMeetingJ_meetingSwapPair_provider, mul_neg])

/-- Additivity, pre-entry vanishing and suffix cancellation give the exact
numerator and normalized quotient in [BI-4.1], with integrability. -/
theorem firstMeeting_reduction_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    ∀ᵐ ω ∂P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω),
      let J := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
          ⟨⟨T, le_rfl⟩, T.2⟩
      let π := polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
      Integrable (fun p => pairPathWeight S b φ ε s T p ω.1 * J p)
        (referencePairLaw ν T x) ∧
      Integrable J π ∧
      (∫ p, pairPathWeight S b φ ε s T p ω.1 * J p ∂referencePairLaw ν T x) =
        firstMeetingNumerator S b φ ε s T ν x ω ∧
      (∫ p, J p ∂π) = firstMeetingNumerator S b φ ε s T ν x ω /
        ((mollifiedPartition S b φ ε s T ν (x 0) ω.1).toReal *
          (mollifiedPartition S b φ ε s T ν (x 1) ω.1).toReal) := by
  have hd := firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
  have : IsProbabilityMeasure (referencePathLaw ν T (x 1)) := by
    unfold referencePathLaw
    infer_instance
  have hc := (postMeeting_cancellation_provider P S b φ ε hε s T hT ν x).2
  have hpre := preEntryJ_eq_zero_provider φ ε T ν x
  have hw := pathWeight_joint_provider P S b φ ε s T
  filter_upwards [hd.2.2.2.quasiMeasurePreserving.ae hc] with ω hω
  dsimp only
  let J := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
  let π := polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
  let Z := fun i : Fin 2 => mollifiedPartition S b φ ε s T ν (x i) ω.1
  have hL (i : Fin 2) := polymerLaw_probability_provider P S b φ ε s T ν (x i) ⟨ω.1, ω.2.1 i⟩
  have hp₀ := (hL 0).2.2
  have hp₁ := (hL 1).2.2
  have : IsProbabilityMeasure π := by dsimp only [π, polymerPairLaw]; infer_instance
  have mJ : Measurable J := measurable_fullJ φ ε T
  have hb (p) : ‖J p‖ ≤ 1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε := by
    rw [Real.norm_eq_abs]
    exact pathFunctionalJ_abs_le_provider φ ε _ _ _
  have hiJ : Integrable J π := (integrable_const _).mono' mJ.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  have hW : Integrable (fun p => pairPathWeight S b φ ε s T p ω.1)
      (referencePairLaw ν T x) := (hL 0).1.mul_prod (hL 1).1
  have hi := hW.mul_bdd mJ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  -- Additivity at the two exact stops, then the two vanishing terms.
  have he : (∫ p, pairPathWeight S b φ ε s T p ω.1 * J p ∂referencePairLaw ν T x) =
      firstMeetingNumerator S b φ ε s T ν x ω := by
    have heq : (fun p => pairPathWeight S b φ ε s T p ω.1 * J p) =ᵐ[referencePairLaw ν T x]
        fun p => pairPathWeight S b φ ε s T p ω.1 * preMeetingJ φ ε p +
          pairPathWeight S b φ ε s T p ω.1 * postMeetingJ φ ε p := by
      filter_upwards [hpre] with p hp
      have ha := pathFunctionalJ_add_provider φ ε (pathDifference p.1 p.2)
        ⟨0, T.2⟩ (supportEntryStop φ ε p) ⟨T, le_rfl⟩
        (show (0 : ℝ≥0) ≤ (supportEntryStop φ ε p).1 from zero_le) (supportEntryStop φ ε p).2
      have hb' := pathFunctionalJ_add_provider φ ε (pathDifference p.1 p.2)
        (supportEntryStop φ ε p) (firstMeetingStop p) ⟨T, le_rfl⟩
        (supportEntryStop_le_firstMeetingStop φ ε p) (firstMeetingStop p).2
      change J p = _ at ha
      rw [hp, zero_add, hb'] at ha
      change J p = preMeetingJ φ ε p + postMeetingJ φ ε p at ha
      rw [ha, mul_add]
    rw [integral_congr_ae heq, integral_add ω.2.2 hω.1, hω.2, add_zero]
    rfl
  have mL : Measurable (fun X => pathWeight S b φ ε s T X ω.1) := by
    have mg : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X, ω.1)) :=
      measurable_id.prodMk measurable_const
    have mh := hw.2.2.2.1.comp mg
    convert mh using 1
    rfl
  have m₁ : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      pathWeight S b φ ε s T p.1 ω.1) := mL.comp measurable_fst
  have m₂ : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      pathWeight S b φ ε s T p.2 ω.1) := mL.comp measurable_snd
  have mW : Measurable (fun p => pairPathWeight S b φ ε s T p ω.1) := by
    have mh := m₁.mul m₂
    convert mh using 1
    rfl
  have hpos (p) : 0 ≤ pairPathWeight S b φ ε s T p ω.1 :=
    mul_nonneg (hw.2.2.2.2 p.1 ω.1).2.1.le (hw.2.2.2.2 p.2 ω.1).2.1.le
  have hπ : π = (referencePairLaw ν T x).withDensity
      (fun p => ENNReal.ofReal (pairPathWeight S b φ ε s T p ω.1) / (Z 0 * Z 1)) := by
    -- Use the shared product density with the same environment and domain witnesses.
    exact polymerLaw_prod_density S b φ ε s T ν (x 0) (x 1) ω.1
      (ω.2.1 0) (ω.2.1 1)
  have hz : 0 < Z 0 * Z 1 :=
    pos_iff_ne_zero.mpr (mul_ne_zero (ω.2.1 0).1.ne' (ω.2.1 1).1.ne')
  have hzt : Z 0 * Z 1 < ⊤ := ENNReal.mul_lt_top (ω.2.1 0).2 (ω.2.1 1).2
  have hn := integral_withDensity_normalized (referencePairLaw ν T x)
    (fun p => pairPathWeight S b φ ε s T p ω.1) J mW hpos (Z 0 * Z 1) hz hzt
    (hπ ▸ hiJ)
  refine ⟨hi, hiJ, he, ?_⟩
  change (∫ p, J p ∂π) = firstMeetingNumerator S b φ ε s T ν x ω /
    ((Z 0).toReal * (Z 1).toReal)
  rw [hπ, hn.2, he, ENNReal.toReal_mul]

/-- The exact Cauchy–Schwarz estimate in [BI-4.1]. The expectation of the
inverse product is parenthesized before its square root; K13 later uses
the fourth inverse moments. All three environment integrals are absolute. -/
theorem firstMeeting_cauchySchwarz_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    let μ := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
    let Z := fun (ω : firstMeetingDomain S b φ ε s T ν x) (i : Fin 2) =>
      (mollifiedPartition S b φ ε s T ν (x i) ω.1).toReal
    let A := fun ω : firstMeetingDomain S b φ ε s T ν x =>
      ∫ p, pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨⟨T, le_rfl⟩, T.2⟩
        ∂polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
    (∀ᵐ ω ∂μ, Integrable
      (fun p => pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩
        ⟨⟨T, le_rfl⟩, T.2⟩)
      (polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩)) ∧
    Integrable (fun ω => |A ω|) μ ∧
    Integrable (fun ω => (Z ω 0 * Z ω 1) ^ (-2 : ℤ)) μ ∧
    Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) μ ∧
    (∫ ω, |A ω| ∂μ) ≤
      Real.sqrt (∫ ω, (Z ω 0 * Z ω 1) ^ (-2 : ℤ) ∂μ) *
        Real.sqrt (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂μ) := by
  let μ := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
  let Z := fun (ω : firstMeetingDomain S b φ ε s T ν x) (i : Fin 2) =>
    (mollifiedPartition S b φ ε s T ν (x i) ω.1).toReal
  let N := firstMeetingNumerator S b φ ε s T ν x
  let A := fun ω : firstMeetingDomain S b φ ε s T ν x =>
    ∫ p, pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
      ∂polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
  let V := fun ω => (Z ω 0 * Z ω 1)⁻¹
  have hd := firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
  have hmp := hd.2.2.2
  have : IsProbabilityMeasure μ := hd.2.2.1
  have : IsProbabilityMeasure (referencePairLaw ν T x) := by
    unfold referencePairLaw referencePathLaw
    infer_instance
  have mz (i : Fin 2) : Measurable (mollifiedPartition S b φ ε s T ν (x i)) := by
    have mg : Measurable (fun ω : Ω => (x i, ω)) := measurable_const.prodMk measurable_id
    have mh := (mollifiedPartition_measurable P S b φ ε s T ν).comp mg
    convert mh using 1
    rfl
  have mV : Measurable V :=
    (((mz 0).ennreal_toReal.comp measurable_subtype_coe).mul
      ((mz 1).ennreal_toReal.comp measurable_subtype_coe)).inv
  -- Pull the fixed-scale fourth inverse moments to the common full-measure domain.
  have h4 (i : Fin 2) : Integrable (fun ω => (Z ω i)⁻¹ ^ 4) μ := by
    have hi := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2 (x i)
    have mpi : MeasurePreserving
        (Subtype.val : polymerDomain S b φ ε s T ν (x i) → Ω) (P.comap Subtype.val) P := by
      refine ⟨measurable_subtype_coe, ?_⟩
      rw [map_comap_subtype_coe hi.1, Measure.restrict_eq_self_of_ae_mem hi.2.1]
    have hm := (mollifiedPartition_real_moment P S b φ ε hε s T hT ν (x i) (-4)
      (Or.inr (by norm_num))).1
    have ht := (mpi.integrable_comp ((mz i).ennreal_toReal.pow_const (-4 : ℝ)).aestronglyMeasurable).mp hm
    have hh := hmp.integrable_comp_of_integrable ht
    simp only [Function.comp_def] at hh
    convert hh using 1
    funext ω
    change (Z ω i)⁻¹ ^ 4 = (Z ω i) ^ (-4 : ℝ)
    rw [Real.rpow_neg, Real.rpow_ofNat, inv_pow]
    exact ENNReal.toReal_nonneg
  have hV2 : Integrable (fun ω => V ω ^ 2) μ := by
    apply ((h4 0).add (h4 1)).mono' (mV.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [V, Pi.add_apply]
    rw [mul_inv_rev]
    nlinarith only [sq_nonneg ((Z ω 0)⁻¹ ^ 2 - (Z ω 1)⁻¹ ^ 2),
      sq_nonneg ((Z ω 0)⁻¹ * (Z ω 1)⁻¹)]
  have hV := (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).mpr hV2
  -- The annealed square moment and finite-measure Jensen control the signed numerator.
  let F := fun z : (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) × Ω =>
    pairPathWeight S b φ ε s T z.1 z.2 * preMeetingJ φ ε z.1
  have mW := (pairPathWeight_meetingSwapPair_ae_provider P S b φ ε s T ν x).1
  have mJ := preMeetingJ_measurable_provider φ ε T
  have mF : Measurable F := by
    have mh := (mW.mul (mJ.comp measurable_snd)).comp measurable_swap
    convert mh using 1
    rfl
  have hF := bounded_pairFunctional_memLp P S b φ ε hε s T hT ν x
    (preMeetingJ φ ε) mJ (1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε)
    (fun p => by rw [Real.norm_eq_abs]; exact pathFunctionalJ_abs_le_provider φ ε _ _ _)
  have hF' : MemLp F 2 ((referencePairLaw ν T x).prod P) := by
    have hh := hF.comp_measurePreserving (Measure.measurePreserving_swap
      (μ := referencePairLaw ν T x) (ν := P))
    convert hh using 1
    rfl
  have hAbs := (finite_abs_integral_memLp_two (referencePairLaw ν T x) P F mF hF').2
  have mN : Measurable N := by
    have mc : Measurable (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω) := measurable_subtype_coe
    have mh := (mF.stronglyMeasurable.integral_prod_left' (μ := referencePairLaw ν T x)).measurable.comp mc
    convert mh using 1
    rfl
  have hN : MemLp N 2 μ := (hAbs.comp_measurePreserving hmp).mono' mN.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      change ‖∫ p, F (p, ω.1) ∂referencePairLaw ν T x‖ ≤ ∫ p, |F (p, ω.1)| ∂referencePairLaw ν T x
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => F (p, ω.1)))
  have hN2 := (memLp_two_iff_integrable_sq mN.aestronglyMeasurable).mp hN
  have hNa : MemLp (fun ω => |N ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hN.norm
  have hr := firstMeeting_reduction_provider P S b φ ε hε s T hT ν x
  have hA : (fun ω => |A ω|) =ᵐ[μ] fun ω => V ω * |N ω| := by
    filter_upwards [hr] with ω hω
    have he : A ω = N ω / (Z ω 0 * Z ω 1) := hω.2.2.2
    rw [he, abs_div, abs_of_pos (mul_pos (ENNReal.toReal_pos (ω.2.1 0).1.ne' (ω.2.1 0).2.ne)
      (ENNReal.toReal_pos (ω.2.1 1).1.ne' (ω.2.1 1).2.ne)), div_eq_mul_inv, mul_comm]
  have hVsq (ω) : V ω ^ 2 = (Z ω 0 * Z ω 1) ^ (-2 : ℤ) := by
    simp only [V, zpow_neg, zpow_ofNat, inv_pow]
  have hInv : Integrable (fun ω => (Z ω 0 * Z ω 1) ^ (-2 : ℤ)) μ := by
    simpa only [hVsq] using hV2
  refine ⟨hr.mono (fun ω hω => hω.2.1), (hV.integrable_mul hNa).congr hA.symm, hInv, hN2, ?_⟩
  rw [integral_congr_ae hA]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω => inv_nonneg.mpr (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    (Filter.Eventually.of_forall fun ω => abs_nonneg (N ω))
    (by simpa only [ENNReal.ofReal_ofNat] using hV)
    (by simpa only [ENNReal.ofReal_ofNat] using hNa)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hCS
  simp only [V, zpow_neg, zpow_ofNat, inv_pow] at hCS ⊢
  exact hCS

end KPZInvariance

end
