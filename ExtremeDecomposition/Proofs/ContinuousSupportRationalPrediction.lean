module

public import ExtremeDecomposition.Proofs.ContinuousSupportRationalPredictionAux
public import ExtremeDecomposition.Proofs.RealPastTailRationalReductionAux
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLaws
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem boundedContinuous_integrable {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (b : BoundedContinuousFunction E ℝ)
    (μ : Measure E) [IsFiniteMeasure μ] : Integrable b μ :=
  (integrable_const ‖b‖).mono' b.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ b.norm_coe_le_norm)

private theorem realTime_condExp_indicator {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) {s t : ℝ} (hst : s < t)
    (B : Set E) (hB : MeasurableSet B) :
    Integrable ((processCoordinate t ⁻¹' B).indicator (fun _ => (1 : ℝ)))
      (P : Measure (ProcessPath (fun _ : ℝ => E))) ∧
    (P : Measure _)[(processCoordinate t ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
      pastLE (fun _ : ℝ => E) s] =ᵐ[(P : Measure _)]
        fun ω => ((p ⟨t - s, (sub_pos.mpr hst).le⟩).val (ω s) B).toReal := by
  classical
  -- The one-coordinate future cylinder has exactly the prescribed transition row.
  let C : Set (FuturePath (fun _ : ℝ => E) s) :=
    (fun y => y ⟨t, hst⟩) ⁻¹' B
  have hC : MeasurableSet C := hB.preimage (measurable_pi_apply _)
  have hchain : (s :: [t]).IsChain (· < ·) := by simp [hst]
  have hevent : {y : FuturePath (fun _ : ℝ => E) s |
      ∀ r : Ioi s, r.val ∈ [t] → y r ∈ B} = C := by
    ext y
    constructor
    · intro hy
      exact hy ⟨t, hst⟩ (List.mem_singleton_self t)
    · intro hy r hr
      have heq : r = ⟨t, hst⟩ := Subtype.ext (List.mem_singleton.mp hr)
      subst r
      exact hy
  obtain ⟨Q, hQ, hcond⟩ := hP s
  have hrow (x : E) : (Q x : Measure _) C =
      (p ⟨t - s, (sub_pos.mpr hst).le⟩).val x B := by
    have h := hQ x [t] hchain (fun _ => B) (fun _ => hB)
    rw [hevent] at h
    simpa [cylinderKernel, Kernel.comp_discard', Kernel.restrict_apply,
      realTimeTransitions] using h
  have hpre : restrictFuture (E := fun _ : ℝ => E) s ⁻¹' C =
      processCoordinate t ⁻¹' B := rfl
  obtain ⟨hint, hce⟩ := hcond C hC
  rw [hpre] at hint hce
  exact ⟨hint, hce.trans (ae_of_all _ fun ω => congrArg ENNReal.toReal (hrow (ω s)))⟩

/-- Dynkin (9.4) predicts a bounded continuous observation by integrating it
against the transition row at the current coordinate. The proof extends the
indicator identity by equality of finite measures on every past event. -/
theorem realTime_condExp_observation {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) (b : BoundedContinuousFunction E ℝ)
    {s t : ℝ} (hst : s < t) :
    (∀ x, Integrable b ((p ⟨t - s, (sub_pos.mpr hst).le⟩).val x)) ∧
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) => b (ω t)) (P : Measure _) ∧
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      ∫ y, b y ∂((p ⟨t - s, (sub_pos.mpr hst).le⟩).val (ω s))) (P : Measure _) ∧
    (P : Measure _)[(fun ω => b (ω t)) | pastLE (fun _ : ℝ => E) s]
      =ᵐ[(P : Measure _)] fun ω =>
        ∫ y, b y ∂((p ⟨t - s, (sub_pos.mpr hst).le⟩).val (ω s)) := by
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P
  let k := (p ⟨t - s, (sub_pos.mpr hst).le⟩).val
  have : IsMarkovKernel k := (p ⟨t - s, (sub_pos.mpr hst).le⟩).property
  let K : @Kernel (ProcessPath (fun _ : ℝ => E)) E MeasurableSpace.pi inferInstance :=
    k.comap (fun ω => ω s) (measurable_pi_apply s)
  have hxt : Measurable (processCoordinate (E := fun _ : ℝ => E) t) := measurable_pi_apply t
  have hm : pastLE (fun _ : ℝ => E) s ≤ MeasurableSpace.pi := RealPastTailReduction.past_le s
  have hcoord : @Measurable (ProcessPath (fun _ : ℝ => E)) E
      (pastLE (fun _ : ℝ => E) s) inferInstance
      (fun ω => ω s) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le (⟨s, le_rfl⟩ : Iic s) le_rfl)
  have hmeas : StronglyMeasurable[pastLE (fun _ : ℝ => E) s]
      (fun ω => ∫ y, b y ∂k (ω s)) :=
    b.continuous.measurable.stronglyMeasurable.integral_kernel.comp_measurable hcoord
  have hbound (ω : ProcessPath (fun _ : ℝ => E)) : ‖∫ y, b y ∂k (ω s)‖ ≤ ‖b‖ := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := k (ω s)) (ae_of_all _ b.norm_coe_le_norm)
  have hint : Integrable (fun ω : ProcessPath (fun _ : ℝ => E) => b (ω t)) μ :=
    (integrable_const ‖b‖).mono'
      (b.continuous.measurable.comp (measurable_pi_apply t)).aestronglyMeasurable
      (ae_of_all _ fun ω => b.norm_coe_le_norm (ω t))
  have hintK : Integrable (fun ω => ∫ y, b y ∂k (ω s)) μ :=
    (integrable_const ‖b‖).mono' (hmeas.mono hm).aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨fun x => boundedContinuous_integrable b (k x), hint, hintK, ?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun _ _ _ => hintK.integrableOn) ?_ hmeas.aestronglyMeasurable
  intro A hA _
  -- On a past event compare the future-coordinate law and the mixture of transition rows.
  have hmeasures : (μ.restrict A).map (processCoordinate t) = K ∘ₘ (μ.restrict A) := by
    apply Measure.ext
    intro B hB
    obtain ⟨hi, hc⟩ := realTime_condExp_indicator p P hP hst B hB
    have hreal : ∫ ω in A, (K ω B).toReal ∂μ =
        (μ (processCoordinate t ⁻¹' B ∩ A)).toReal := by
      calc
        _ = ∫ ω in A, μ[(processCoordinate t ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
            pastLE (fun _ : ℝ => E) s] ω ∂μ :=
          integral_congr_ae (ae_restrict_of_ae hc.symm)
        _ = ∫ ω in A, (processCoordinate t ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ :=
          setIntegral_condExp hm hi hA
        _ = _ := by
          rw [setIntegral_indicator (hB.preimage hxt), integral_const]
          simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
          rw [Set.inter_comm]
    have hfinite : (∫⁻ ω in A, K ω B ∂μ) ≠ ∞ := by
      apply ne_top_of_le_ne_top (by simp : (∫⁻ _ω in A, (1 : ℝ≥0∞) ∂μ) ≠ ∞)
      exact lintegral_mono fun _ => prob_le_one
    rw [Measure.map_apply hxt hB,
      Measure.restrict_apply (hB.preimage hxt),
      Measure.bind_apply hB K.aemeasurable]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfinite).mp
    exact hreal.symm.trans (integral_toReal
      (K.measurable_coe hB).aemeasurable (ae_of_all _ fun ω => (measure_ne_top (K ω) B).lt_top))
  -- Equality of these finite measures extends the indicator calculation to b.
  have hmap : (∫ y, b y ∂((μ.restrict A).map (processCoordinate t))) =
      ∫ ω in A, b (ω t) ∂μ :=
    integral_map hxt.aemeasurable b.continuous.measurable.aestronglyMeasurable
  have hcomp : (∫ y, b y ∂(K ∘ₘ (μ.restrict A))) = ∫ ω in A, ∫ y, b y ∂K ω ∂μ := by
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (boundedContinuous_integrable b _)
  rw [hmeasures] at hmap
  exact hcomp.symm.trans hmap

private theorem realTime_observation_memLp {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (b : BoundedContinuousFunction E ℝ) (t : ℝ) :
    MemLp (fun ω : ProcessPath (fun _ : ℝ => E) => b (ω t)) 2 (P : Measure _) :=
  MemLp.of_bound (b.continuous.measurable.comp (measurable_pi_apply t)).aestronglyMeasurable
    ‖b‖ (ae_of_all _ fun ω => b.norm_coe_le_norm (ω t))

private theorem realTime_marginal_eq_zero {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : realTimeStationaryMarkovLaws p) (t : ℝ) :
    (P.val : Measure (ProcessPath (fun _ : ℝ => E))).map
      (processCoordinate (E := fun _ : ℝ => E) t) =
    (P.val : Measure (ProcessPath (fun _ : ℝ => E))).map
      (processCoordinate (E := fun _ : ℝ => E) 0) := by
  have h0 : Measurable (processCoordinate (E := fun _ : ℝ => E) 0) := measurable_pi_apply 0
  calc
    _ = (P.val : Measure _).map (processCoordinate 0 ∘ realTimeShift t) := by
      congr 1
      ext ω
      change ω t = ω ((0 : ℝ) + t)
      rw [zero_add]
    _ = ((P.val : Measure _).map (realTimeShift t)).map (processCoordinate 0) :=
      (Measure.map_map h0 (P.property.2 t).measurable).symm
    _ = _ := by rw [(P.property.2 t).map_eq]

private theorem realTime_prediction_error_translate {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (P : realTimeStationaryMarkovLaws p) (b : BoundedContinuousFunction E ℝ)
    (t r : ℝ) (hr : r < 0) :
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω t) - (P.val : Measure _)[(fun ω => b (ω t)) |
        pastLE (fun _ : ℝ => E) (t + r)] ω) ^ 2) (P.val : Measure _) ∧
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω 0) - (P.val : Measure _)[(fun ω => b (ω 0)) |
        pastLE (fun _ : ℝ => E) r] ω) ^ 2) (P.val : Measure _) ∧
    (∫ ω : ProcessPath (fun _ : ℝ => E),
      (b (ω t) - (P.val : Measure _)[(fun ω => b (ω t)) |
        pastLE (fun _ : ℝ => E) (t + r)] ω) ^ 2 ∂(P.val : Measure _)) =
    ∫ ω : ProcessPath (fun _ : ℝ => E),
      (b (ω 0) - (P.val : Measure _)[(fun ω => b (ω 0)) |
        pastLE (fun _ : ℝ => E) r] ω) ^ 2 ∂(P.val : Measure _) := by
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P.val
  have hform (s u : ℝ) (hsu : s < u) :
      (∫ ω, (b (ω u) - μ[(fun ω => b (ω u)) | pastLE (fun _ : ℝ => E) s] ω) ^ 2 ∂μ) =
      (∫ ω, b (ω u) ^ 2 ∂μ) - ∫ ω,
        (∫ y, b y ∂((p ⟨u - s, (sub_pos.mpr hsu).le⟩).val (ω s))) ^ 2 ∂μ := by
    -- The conditional-variance identity and (9.4) identify the prediction norm.
    rw [(integral_squared_prediction_error μ _ (RealPastTailReduction.past_le s) _
      (realTime_observation_memLp P.val b u)).2.2.2]
    congr 1
    apply integral_congr_ae
    filter_upwards [(realTime_condExp_observation p P.val P.property.1 b hsu).2.2.2]
      with ω hω using congrArg (fun x : ℝ => x ^ 2) hω
  have hcoord (f : E → ℝ) (hf : StronglyMeasurable f) (u : ℝ) :
      (∫ ω, f (ω u) ∂μ) = ∫ ω, f (ω 0) ∂μ := by
    -- Stationarity makes every one-coordinate integral independent of its time.
    have hu : Measurable (processCoordinate (E := fun _ : ℝ => E) u) := measurable_pi_apply u
    have h0 : Measurable (processCoordinate (E := fun _ : ℝ => E) 0) := measurable_pi_apply 0
    calc
      _ = ∫ x, f x ∂μ.map (processCoordinate u) :=
        (integral_map_of_stronglyMeasurable hu hf).symm
      _ = ∫ x, f x ∂μ.map (processCoordinate 0) := by
        rw [realTime_marginal_eq_zero p P u]
      _ = _ := integral_map_of_stronglyMeasurable h0 hf
  have htr : t + r < t := add_lt_of_neg_right t hr
  refine ⟨(integral_squared_prediction_error μ _ (RealPastTailReduction.past_le (t + r)) _
    (realTime_observation_memLp P.val b t)).1,
    (integral_squared_prediction_error μ _ (RealPastTailReduction.past_le r) _
      (realTime_observation_memLp P.val b 0)).1, ?_⟩
  -- Equal positive gaps have the same transition row and the same marginal law.
  have hgap : (⟨t - (t + r), (sub_pos.mpr htr).le⟩ : ℝ≥0) =
      ⟨0 - r, (sub_pos.mpr hr).le⟩ := Subtype.ext (by ring)
  rw [hform (t + r) t htr, hform r 0 hr, hgap]
  apply congrArg₂ (fun x y : ℝ => x - y)
  · exact hcoord (fun x => b x ^ 2) (b.continuous.measurable.stronglyMeasurable.pow 2) t
  · have hm : StronglyMeasurable (fun x =>
        (∫ y, b y ∂((p ⟨0 - r, (sub_pos.mpr hr).le⟩).val x)) ^ 2) :=
      b.continuous.measurable.stronglyMeasurable.integral_kernel.pow 2
    exact (hcoord _ hm (t + r)).trans (hcoord _ hm r).symm

/-- Every bounded continuous real-time observation has a measurable rational
version under continuous rational support. This is the prediction step of the
Q2 consequence of Dynkin §9.2: stationarity and nested past projections reduce
the error to rational increments, followed by almost-sure subsequence descent. -/
theorem realTime_observation_has_rational_version {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : realTimeStationaryMarkovLaws p)
    (hD : (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (Set.range (continuousPathSkeleton (E := E))) = 1)
    (b : BoundedContinuousFunction E ℝ) (t : ℝ) :
    ∃ g : ProcessPath (fun _ : ℚ => E) → ℝ, Measurable g ∧
      (fun ω => b (ω t)) =ᵐ[(P.val : Measure _)] (fun ω => g (rationalSkeleton ω)) := by
  classical
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P.val
  let f : ProcessPath (fun _ : ℝ => E) → ℝ := fun ω => b (ω t)
  have hf : MemLp f 2 μ := realTime_observation_memLp P.val b t
  -- Choose rational past cutoffs and rational negative gaps slightly larger than their gaps.
  obtain ⟨q, _, hqlt, hqt⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hex (n : ℕ) : ∃ r : ℚ, 2 * ((q n : ℝ) - t) < r ∧ (r : ℝ) < (q n : ℝ) - t :=
    exists_rat_btwn (by linarith [hqlt n])
  choose r hrlo hrhi using hex
  have hrneg (n : ℕ) : (r n : ℝ) < 0 := (hrhi n).trans (sub_neg.mpr (hqlt n))
  have hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => (q n : ℝ) - t) atTop (𝓝 0) := by
      simpa only [sub_self] using hqt.sub_const t
    have hlower : Tendsto (fun n => 2 * ((q n : ℝ) - t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hupper.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun n => (hrlo n).le) (fun n => (hrhi n).le)
  -- At each cutoff the Markov prediction uses just one rational coordinate.
  let G (n : ℕ) (z : ProcessPath (fun _ : ℚ => E)) : ℝ :=
    ∫ y, b y ∂((p ⟨t - (q n : ℝ), (sub_pos.mpr (hqlt n)).le⟩).val (z (q n)))
  let F (n : ℕ) (ω : ProcessPath (fun _ : ℝ => E)) : ℝ := G n (rationalSkeleton ω)
  have hG (n : ℕ) : StronglyMeasurable (G n) :=
    b.continuous.measurable.stronglyMeasurable.integral_kernel.comp_measurable
      (measurable_pi_apply (q n))
  have hce (n : ℕ) : μ[f | pastLE (fun _ : ℝ => E) (q n : ℝ)] =ᵐ[μ] F n :=
    (realTime_condExp_observation p P.val P.property.1 b (hqlt n)).2.2.2
  have hdiff (n : ℕ) : MemLp (F n - f) 2 μ :=
    ((memLp_congr_ae (hce n)).mp (hf.condExp one_le_two)).sub hf
  -- Nested cutoffs, translation to terminal time zero, and the earlier-observation comparison.
  have herror (n : ℕ) : (∫ ω, (F n ω - f ω) ^ 2 ∂μ) ≤
      ∫ ω, (b (ω (r n : ℝ)) - b (ω 0)) ^ 2 ∂μ := by
    have hcut : t + (r n : ℝ) ≤ (q n : ℝ) := by linarith [hrhi n]
    have hmono := integral_squared_prediction_error_antitone μ
      (pastLE (fun _ : ℝ => E) (t + (r n : ℝ)))
      (pastLE (fun _ : ℝ => E) (q n : ℝ))
      (RealPastTailReduction.past_mono hcut) (RealPastTailReduction.past_le _) f hf
    have hcoord : @Measurable (ProcessPath (fun _ : ℝ => E)) E
        (pastLE (fun _ : ℝ => E) (r n : ℝ)) inferInstance (fun ω => ω (r n : ℝ)) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le
        (⟨(r n : ℝ), le_rfl⟩ : Iic (r n : ℝ)) le_rfl)
    have hbest := integral_squared_prediction_error_le μ
      (pastLE (fun _ : ℝ => E) (r n : ℝ)) (RealPastTailReduction.past_le _)
      (fun ω => b (ω 0)) (fun ω => b (ω (r n : ℝ)))
      (realTime_observation_memLp P.val b 0) (realTime_observation_memLp P.val b _)
      (b.continuous.measurable.stronglyMeasurable.comp_measurable hcoord)
    calc
      _ = ∫ ω, (f ω - μ[f | pastLE (fun _ : ℝ => E) (q n : ℝ)] ω) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hce n] with ω hω
        rw [hω, sub_sq_comm]
      _ ≤ _ := hmono.2.2
      _ = _ := (realTime_prediction_error_translate p P b t (r n : ℝ) (hrneg n)).2.2
      _ ≤ _ := by simpa only [sub_sq_comm] using hbest.2.2
  -- Rational support makes the upper bounds tend to zero in mean square.
  have hzero : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
  have hinc : Tendsto (fun n => ∫ ω : ProcessPath (fun _ : ℝ => E),
      (b (ω (r n : ℝ)) - b (ω 0)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := (realTime_rational_squared_increment_tendsto_zero P.val hD b (0 : ℚ) r
      (by simpa only [hzero] using hrlim)).2
    rw [hzero] at h
    exact h
  have herr : Tendsto (fun n => ∫ ω, (F n ω - f ω) ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinc
      (fun _ => integral_nonneg fun _ => sq_nonneg _) herror
  -- Mean-square convergence gives convergence in measure and an almost-sure subsequence.
  have hnorm (n : ℕ) : eLpNorm (F n - f) 2 μ =
      ENNReal.ofReal ((∫ ω, (F n ω - f ω) ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hdiff n)]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hLp : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0) := by
    simp_rw [hnorm]
    have hpow := herr.rpow_const_nhds_zero (p := (2 : ℝ)⁻¹) (by norm_num)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hpow
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hLp).exists_seq_tendsto_ae
  -- The measurable subsequential limit is defined on rational path space itself.
  let g (z : ProcessPath (fun _ : ℚ => E)) : ℝ := limUnder atTop (fun n => G (ns n) z)
  have hg : Measurable g := (StronglyMeasurable.limUnder (fun n => hG (ns n))).measurable
  refine ⟨g, hg, ?_⟩
  filter_upwards [hns] with ω hω
  exact hω.limUnder_eq.symm

end ExtremeDecomposition

end
