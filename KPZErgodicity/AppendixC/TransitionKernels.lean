module

public import KPZErgodicity.Frozen.AppendixC.Extension.SheKernel
public import KPZErgodicity.AppendixC.MeasurableEvolution
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import PathLaws.Measure.ReadoutLaws
public import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
public import KPZErgodicity.AppendixC.Provider.Extension.Restart
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
public import KPZErgodicity.AppendixC.SlabFactorization
import PathLaws.Measure.IndependentKernel
import GreensCDRP.Noise.SigmaBasic
import Mathlib

/-! The physical transition laws and their Markov semigroup in `SHE-kernel` and `lm:SHE-MC`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `SHE-kernel`: the guarded physical law is a probability measure. -/
theorem sheKernel_probability (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S) (f : State) :
    IsProbabilityMeasure (sheKernel M S t f) := by
  let := (sample_probability_provider M).2.1
  unfold sheKernel
  infer_instance

/-- `SHE-kernel`: elapsed time and starting state jointly determine a measurable law. -/
theorem sheKernel_jointly_measurable (M : SHEModel Ω) (S : ℝ) :
    Measurable (fun q : ℝ≥0 × State =>
      sheKernel M S ⟨S + (q.1 : ℝ), le_add_of_nonneg_right q.1.2⟩ q.2) := by
  let := (sample_probability_provider M).2.1
  have hm := (measurable_sols M S).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  exact PathLaws.measurable_readout_law (sampleProbability M) _ hm

/-- `SHE-kernel`: the zero-duration law is the point mass at the initial state. -/
theorem sheKernel_initial (M : SHEModel Ω) (S : ℝ) (f : State) :
    sheKernel M S ⟨S, le_rfl⟩ f = Measure.dirac f := by
  let := (sample_probability_provider M).2.1
  simp only [sheKernel, sols_initial, Measure.map_const, measure_univ, one_smul]

/-- `eq:cov.shift`: covariance identifies normalized states on both regular domains. -/
theorem sols_shift_covariance (M : SHEModel Ω) (u S : ℝ) (t : Set.Ici S) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω)
      (h' : IsRegularSample M (M.noiseShift u ω)) (f : State),
      sols M S t ⟨M.noiseShift u ω, h'⟩ f =
        sols M (S + u) ⟨t.1 + u, (add_le_add_iff_right u).mpr t.2⟩ ⟨ω, h⟩ f := by
  filter_upwards [physical_solution_shift_covariance M u] with ω hcov
  intro h h' f
  have hphys (x : ℝ) := hcov S t f.1 x
  -- Normalization uses the same numerator and denominator after translating time.
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (physicalSolution M S t (M.noiseShift u ω) f.1 x).toReal /
      (physicalSolution M S t (M.noiseShift u ω) f.1 0).toReal = _
  rw [hphys, hphys]
  rfl

private theorem sols_time_congr (M : SHEModel Ω) {S T : ℝ} (hST : S = T)
    (t : Set.Ici S) (u : Set.Ici T) (htu : t.1 = u.1) (ω : Sample M) (f : State) :
    sols M S t ω f = sols M T u ω f := by
  subst T
  have htu' : t = u := Subtype.ext htu
  subst u
  rfl

/-- `SHE-kernel`: arbitrary fixed real shifts preserve the physical evolution law. -/
theorem sheKernel_time_homogeneous (M : SHEModel Ω) (S : ℝ) (t : ℝ≥0) (f : State) :
    sheKernel M S ⟨S + (t : ℝ), le_add_of_nonneg_right t.2⟩ f =
      sheKernel M 0 ⟨(t : ℝ), t.2⟩ f := by
  obtain ⟨hp, _, hpm, hshift⟩ := sample_probability_provider M
  obtain ⟨hq, _, hqm⟩ := hshift S
  let F : Sample M → State := fun ω =>
    sols M S ⟨S + (t : ℝ), le_add_of_nonneg_right t.2⟩ ω f
  let G : ShiftedSample M S → State := fun ω =>
    sols M 0 ⟨(t : ℝ), t.2⟩ (shiftSample M S ω) f
  have hF : Measurable F :=
    (((readouts_measurable_provider M).1 S).2 _).of_uncurry_right
  have hsol : Measurable (fun ω : Sample M => sols M 0 ⟨(t : ℝ), t.2⟩ ω f) :=
    (((readouts_measurable_provider M).1 0).2 _).of_uncurry_right
  have hG : Measurable G := hsol.comp (shiftSample_measurePreserving M S).measurable
  have hfull : ∀ᵐ ω ∂M.probability, IsRegularSample M ω :=
    physical_solution_regular_ae_provider M
  have hfull' : ∀ᵐ ω ∂M.probability, IsRegularSample M (M.noiseShift S ω) :=
    (M.shiftPreserving S).quasiMeasurePreserving.ae hfull
  have heq : Measure.map F (sampleProbability M) =
      Measure.map G (shiftedProbability M S) := by
    apply PathLaws.subtype_readout_law_eq M.probability _ _ hp hq _ _ hpm hqm F G hF hG hfull hfull'
    filter_upwards [sols_shift_covariance M S 0 ⟨(t : ℝ), t.2⟩] with ω hω
    intro h h'
    have hc := hω h h' f
    exact (sols_time_congr M (zero_add S) _
      ⟨S + (t : ℝ), le_add_of_nonneg_right t.2⟩ (add_comm _ _) ⟨ω, h⟩ f).symm.trans hc.symm
  change Measure.map F (sampleProbability M) = _
  rw [heq]
  change Measure.map ((fun ω : Sample M => sols M 0 ⟨(t : ℝ), t.2⟩ ω f) ∘
    shiftSample M S) (shiftedProbability M S) = _
  rw [← Measure.map_map hsol (shiftSample_measurePreserving M S).measurable,
    (shiftSample_measurePreserving M S).map_eq]
  rfl

/-- `b379`: the normalized state is read from an equal-time logarithmic ratio. -/
theorem sols_eq_exp_bS (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S)
    (ω : Sample M) (f : State) (x : ℝ) :
    (sols M S t ω f).1.1 x =
      Real.exp (bS M S ω f ⟨(t.1, 0, t.1, x), t.2, t.2⟩) := by
  change (physicalSolution M S t ω.1 f.1 x).toReal /
      (physicalSolution M S t ω.1 f.1 0).toReal =
    Real.exp (Real.log (physicalSolution M S t ω.1 f.1 x).toReal -
      Real.log (physicalSolution M S t ω.1 f.1 0).toReal)
  rw [Real.exp_sub, Real.exp_log (((ω.2 S f.1).valid t).2.2.1 _),
    Real.exp_log (((ω.2 S f.1).valid t).2.2.1 0)]

/-- `b400`: the cocycle restart identity also restarts normalized states. -/
theorem sols_restart (M : SHEModel Ω) (S T U : ℝ) (hST : S < T) (hTU : T ≤ U) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω) (f : State),
      sols M S ⟨U, hST.le.trans hTU⟩ ⟨ω, h⟩ f =
        sols M T ⟨U, hTU⟩ ⟨ω, h⟩ (sols M S ⟨T, hST.le⟩ ⟨ω, h⟩ f) := by
  filter_upwards [restart_provider M S T hST] with ω hrestart
  obtain ⟨h, hr⟩ := hrestart
  intro h' f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [sols_eq_exp_bS, sols_eq_exp_bS]
  apply congrArg Real.exp
  exact congrArg (fun b : C(RS T, ℝ) => b ⟨(U, 0, U, x), hTU, hTU⟩) (hr f)

private theorem sample_earlyField_le (M : SHEModel Ω) (T : ℝ) :
    sampleProductField M (earlyField M T) ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
  apply sampleProductField_le
  exact sup_le ((MeasurableSpace.comap_mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le) measurable_snd.comap_le

private theorem sample_middleField_le (M : SHEModel Ω) (T U : ℝ) (hTU : T < U) :
    sampleProductField M (middleField M T U hTU) ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
  apply sampleProductField_le
  exact (MeasurableSpace.comap_mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le

private theorem state_history_measurable (M : SHEModel Ω) (S T : ℝ) (hST : S ≤ T) :
    Measurable[sampleProductField M (earlyField M T)]
      (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2) := by
  apply Measurable.of_comap_le
  exact (le_iSup_of_le (⟨⟨T, hST⟩, le_rfl⟩ : {t : Set.Ici S // (t : ℝ) ≤ T})
    le_rfl).trans (le_sup_right.trans (history_le_sample_earlyField M S T))

private theorem middle_readout_measurable (M : SHEModel Ω) (T U : ℝ) (hTU : T < U) :
    Measurable[(sampleProductField M (middleField M T U hTU)).prod inferInstance]
      (fun q : (Sample M × State) × State => sols M T ⟨U, hTU.le⟩ q.1.1 q.2) := by
  have hp : Measurable[
      (sampleProductField M (middleField M T U hTU)).prod inferInstance,
      sampleProductField M
        ((GreensCDRP.noiseSigma M.probability M.noise T U
          (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance)]
      (fun q : (Sample M × State) × State => (q.1.1, q.2)) := by
    apply Measurable.of_comap_le
    simp only [sampleProductField, middleField, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, MeasurableSpace.prod]
    exact le_rfl
  have h := middle_slab_sols_measurable M T U hTU
  exact Measurable.comp (g := fun z : Sample M × State => sols M T ⟨U, hTU.le⟩ z.1 z.2)
    (f := fun q : (Sample M × State) × State => (q.1.1, q.2)) h hp

/-- `lm:SHE-MC`: restart and independent slabs give an integrable strict-time
composition law. -/
theorem sheKernel_comp_strict (M : SHEModel Ω) (T U : ℝ) (hT : 0 < T) (hTU : T < U)
    (f : State) (C : Set State) (hC : MeasurableSet C) :
    Integrable (fun g => (sheKernel M T ⟨U, hTU.le⟩ g).real C)
      (sheKernel M 0 ⟨T, hT.le⟩ f) ∧
    (sheKernel M 0 ⟨U, hT.le.trans hTU.le⟩ f).real C =
      ∫ g, (sheKernel M T ⟨U, hTU.le⟩ g).real C ∂sheKernel M 0 ⟨T, hT.le⟩ f := by
  let := (sample_probability_provider M).2.1
  let μ := (sampleProbability M).prod (Measure.dirac f)
  let A := sampleProductField M (earlyField M T)
  let B := sampleProductField M (middleField M T U hTU)
  let : MeasurableSpace (Sample M × State) :=
    (inferInstance : MeasurableSpace (Sample M)).prod (borel State)
  let Z := fun z : Sample M × State => sols M 0 ⟨T, hT.le⟩ z.1 z.2
  let Y := fun z : Sample M × State => sols M 0 ⟨U, hT.le.trans hTU.le⟩ z.1 z.2
  let H := fun q : (Sample M × State) × State =>
    C.indicator (fun _ => (1 : ℝ)) (sols M T ⟨U, hTU.le⟩ q.1.1 q.2)
  have hA := sample_earlyField_le M T
  have hB := sample_middleField_le M T U hTU
  have hZ : Measurable[A] Z := state_history_measurable M 0 T hT.le
  have hZm : Measurable Z := hZ.mono hA le_rfl
  have hY : Measurable Y := ((readouts_measurable_provider M).1 0).2 _
  have hH : Measurable[B.prod inferInstance] H :=
    (measurable_const.indicator hC).comp (middle_readout_measurable M T U hTU)
  have hbound : ∃ D : ℝ, ∀ q, |H q| ≤ D := by
    refine ⟨1, fun q => ?_⟩
    by_cases hq : sols M T ⟨U, hTU.le⟩ q.1.1 q.2 ∈ C
    · simp only [H, indicator_of_mem hq, abs_one, le_refl]
    · simp only [H, indicator_of_notMem hq, abs_zero, zero_le_one]
  have hind : Indep A B μ :=
    (sample_three_slab_indep M (Measure.dirac f) T U hTU).indep
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  -- Average the future readout against the law of the early state.
  obtain ⟨_, _, houter, heq⟩ :=
    PathLaws.integral_independent_readout μ A B hA hB hind Z hZ H hH hbound
  have hzlaw : Measure.map Z μ = sheKernel M 0 ⟨T, hT.le⟩ f := by
    rw [show μ = Measure.map (fun ω : Sample M => (ω, f)) (sampleProbability M) from
      Measure.prod_dirac f, Measure.map_map hZm measurable_prodMk_right]
    rfl
  have hylaw : Measure.map Y μ = sheKernel M 0 ⟨U, hT.le.trans hTU.le⟩ f := by
    rw [show μ = Measure.map (fun ω : Sample M => (ω, f)) (sampleProbability M) from
      Measure.prod_dirac f, Measure.map_map hY measurable_prodMk_right]
    rfl
  have hrestart : ∀ᵐ z ∂μ, Y z = sols M T ⟨U, hTU.le⟩ z.1 (Z z) := by
    have hr : ∀ᵐ ω ∂sampleProbability M, ∀ g : State,
        sols M 0 ⟨U, hT.le.trans hTU.le⟩ ω g =
          sols M T ⟨U, hTU.le⟩ ω (sols M 0 ⟨T, hT.le⟩ ω g) := by
      have hp : MeasurePreserving (Subtype.val : Sample M → Ω)
          (sampleProbability M) M.probability :=
        ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩
      filter_upwards [hp.quasiMeasurePreserving.ae (sols_restart M 0 T U hT hTU.le)] with ω hω
      exact hω ω.2
    filter_upwards [(measurePreserving_fst (μ := sampleProbability M) (ν := Measure.dirac f)).quasiMeasurePreserving.ae hr] with z hz
    exact hz z.2
  have hleft : (∫ z, H (z, Z z) ∂μ) =
      (sheKernel M 0 ⟨U, hT.le.trans hTU.le⟩ f).real C := by
    rw [← hylaw, (PathLaws.readout_law_real μ Y hY C hC).2]
    apply integral_congr_ae
    filter_upwards [hrestart] with z hz
    exact congrArg (C.indicator (fun _ => (1 : ℝ))) hz.symm
  have hinner (g : State) : (∫ z, H (z, g) ∂μ) =
      (sheKernel M T ⟨U, hTU.le⟩ g).real C := by
    have hsol : Measurable (fun ω : Sample M => sols M T ⟨U, hTU.le⟩ ω g) :=
      (((readouts_measurable_provider M).1 T).2 _).of_uncurry_right
    rw [show μ = Measure.map (fun ω : Sample M => (ω, f)) (sampleProbability M) from
      Measure.prod_dirac f]
    have hsec : Measurable (fun z : Sample M × State => H (z, g)) :=
      (hH.mono (sup_le_sup (MeasurableSpace.comap_mono hB) le_rfl) le_rfl).comp
        (measurable_id.prodMk measurable_const)
    have he := integral_map (μ := sampleProbability M)
      (φ := fun ω : Sample M => (ω, f))
      measurable_prodMk_right.aemeasurable hsec.aestronglyMeasurable
    exact he.trans (PathLaws.readout_law_real (sampleProbability M) _ hsol C hC).2.symm
  rw [hzlaw] at houter
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using houter
  · rw [hleft, hzlaw] at heq
    simpa only [hinner] using heq

/-- `lm:SHE-MC`: continuous guarded paths give stochastic continuity at zero. -/
theorem sheKernel_stochastically_continuous (M : SHEModel Ω)
    (b : State →ᵇ ℝ) (f : State) :
    (∀ t : ℝ≥0, Integrable b (sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)) ∧
    Tendsto (fun t : ℝ≥0 => ∫ g, b g ∂sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (b f)) := by
  let := (sample_probability_provider M).2.1
  have hprob (t : ℝ≥0) := sheKernel_probability M 0 ⟨(t : ℝ), t.2⟩ f
  have hi (t : ℝ≥0) : Integrable b (sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) := by
    let := hprob t
    exact b.integrable _
  refine ⟨hi, ?_⟩
  have hm (t : ℝ≥0) : Measurable (fun ω : Sample M =>
      sols M 0 ⟨(t : ℝ), t.2⟩ ω f) :=
    (((readouts_measurable_provider M).1 0).2 ⟨(t : ℝ), t.2⟩).of_uncurry_right
  have hmap (t : ℝ≥0) : (∫ g, b g ∂sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) =
      ∫ ω, b (sols M 0 ⟨(t : ℝ), t.2⟩ ω f) ∂sampleProbability M :=
    integral_map (hm t).aemeasurable b.continuous.measurable.aestronglyMeasurable
  simp_rw [hmap]
  have hc (ω : Sample M) : Continuous (fun t : ℝ≥0 =>
      b (sols M 0 ⟨(t : ℝ), t.2⟩ ω f)) :=
    b.continuous.comp ((continuous_sols M 0) ω f)
  have ht (ω : Sample M) : Tendsto (fun t : ℝ≥0 =>
      b (sols M 0 ⟨(t : ℝ), t.2⟩ ω f))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (b f)) := by
    simpa only [NNReal.coe_zero, sols_initial] using
      ((hc ω).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := sampleProbability M) (fun _ => ‖b‖)
    (Eventually.of_forall (fun t =>
      (b.continuous.measurable.comp (hm t)).aestronglyMeasurable))
    (Eventually.of_forall (fun _ => ae_of_all _ (fun _ => b.norm_coe_le_norm _)))
    (integrable_const _) (ae_of_all _ ht)
  simpa only [Function.comp_apply, integral_const, probReal_univ, one_smul] using hd

private theorem sheKernel_elapsed_zero (M : SHEModel Ω) (t : ℝ≥0) (f : State) :
    sheKernel M 0 ⟨0 + (t : ℝ), le_add_of_nonneg_right t.2⟩ f =
      sheKernel M 0 ⟨(t : ℝ), t.2⟩ f := by
  congr 1
  exact Subtype.ext (zero_add _)

/-- `SHE-kernel`, `lm:SHE-MC`: the guarded physical laws form a jointly measurable,
 time-homogeneous Markov semigroup with stochastic continuity at zero. -/
theorem exists_she_markov_semigroup (M : SHEModel Ω) :
    ∃ K : ℝ≥0 → Kernel State State,
      (∀ t, IsMarkovKernel (K t)) ∧
      Measurable (fun q : ℝ≥0 × State => K q.1 q.2) ∧
      (∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) ∧
      (∀ (S : ℝ) (t : ℝ≥0) f,
        sheKernel M S
          ⟨S + (t : ℝ), le_add_of_nonneg_right t.2⟩ f = K t f) ∧
      (∀ f, K 0 f = Measure.dirac f) ∧
      (∀ s t f A, MeasurableSet A →
        Integrable (fun g => (K t g).real A) (K s f) ∧
        (K (s + t) f).real A =
          ∫ g, (K t g).real A ∂K s f) ∧
      ∀ (b : State →ᵇ ℝ) f,
        (∀ t, Integrable b (K t f)) ∧
        Tendsto (fun t : ℝ≥0 => ∫ g, b g ∂K t f)
          (nhdsWithin 0 (Ioi 0)) (𝓝 (b f)) := by
  have hm := sheKernel_jointly_measurable M 0
  simp_rw [sheKernel_elapsed_zero] at hm
  -- Package the measurable probability laws as genuine Markov kernels.
  let K : ℝ≥0 → Kernel State State := fun t =>
    ⟨fun f => sheKernel M 0 ⟨(t : ℝ), t.2⟩ f, hm.of_uncurry_left⟩
  have hmark (t : ℝ≥0) : IsMarkovKernel (K t) :=
    ⟨fun f => sheKernel_probability M 0 _ f⟩
  have hzero (f : State) : K 0 f = Measure.dirac f := sheKernel_initial M 0 f
  refine ⟨K, hmark, hm, fun _ _ => rfl, sheKernel_time_homogeneous M,
    hzero, ?_, sheKernel_stochastically_continuous M⟩
  intro s t f A hA
  let := hmark s
  let := hmark t
  -- Each transition probability is measurable and bounded by one.
  have hi : Integrable (fun g => (K t g).real A) (K s f) := by
    refine ⟨(ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hA).comp (K t).measurable)).aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded (C := 1)
    exact ae_of_all _ (fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  refine ⟨hi, ?_⟩
  -- At either identity endpoint, composition is integration against a point mass.
  by_cases hs : s = 0
  · simp only [hs, zero_add, hzero]
    exact (integral_dirac' _ f
      (ENNReal.measurable_toReal.comp ((K t).measurable_coe hA)).stronglyMeasurable).symm
  by_cases ht : t = 0
  · simp only [ht, add_zero, hzero]
    rw [← integral_indicator_one hA]
    congr 1
    funext g
    by_cases hg : g ∈ A
    · simp only [Measure.real, Measure.dirac_apply' _ hA, indicator_of_mem hg,
        Pi.one_apply, ENNReal.toReal_one]
    · simp only [Measure.real, Measure.dirac_apply' _ hA, indicator_of_notMem hg,
        ENNReal.toReal_zero]
  -- Positive legs use restart followed by independent-slab averaging.
  have hspos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have htpos : (s : ℝ) < (s : ℝ) + (t : ℝ) :=
    lt_add_of_pos_right _ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
  have hc := sheKernel_comp_strict M (s : ℝ) ((s : ℝ) + (t : ℝ)) hspos htpos f A hA
  have hh (g : State) : sheKernel M (s : ℝ)
      ⟨(s : ℝ) + (t : ℝ), htpos.le⟩ g = K t g :=
    sheKernel_time_homogeneous M (s : ℝ) t g
  simp_rw [hh] at hc
  change (sheKernel M 0 ⟨((s + t : ℝ≥0) : ℝ), (s + t).2⟩ f).real A = _
  exact hc.2

/-- `b400`, `b419`: state restart also includes the identity-time branch. -/
theorem sols_restart_le (M : SHEModel Ω) (S T U : ℝ)
    (hST : S ≤ T) (hTU : T ≤ U) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω) (f : State),
      sols M S ⟨U, hST.trans hTU⟩ ⟨ω, h⟩ f =
        sols M T ⟨U, hTU⟩ ⟨ω, h⟩ (sols M S ⟨T, hST⟩ ⟨ω, h⟩ f) := by
  rcases eq_or_lt_of_le hST with heq | hlt
  · subst T
    exact ae_of_all _ fun ω h f => by rw [sols_initial]
  · exact sols_restart M S T U hlt hTU

end KPZErgodicity.AppendixCExtension
