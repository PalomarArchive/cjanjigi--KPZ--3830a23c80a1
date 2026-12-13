module

public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianStateLaw
public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import KPZErgodicity.State.ProfileBorelCoordinates
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

/-- The Brownian tilt belongs almost surely to the profile domain, by
`brownian_tilt_initial_data_provider`. -/
theorem brownian_profile_domain_ae
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    ∀ᵐ b ∂Q, b ∈ brownianProfileDomain lam := by
  have hd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q (fun b => b)).mp hQ
  -- The common Brownian tilt event provides all Gaussian-weight integrals.
  filter_upwards [brownian_tilt_initial_data_provider Q hd] with b hb
  have hf := (hb lam).1
  change Continuous (fun x => KPZInvariance.initialProfile b lam x) ∧
    (∀ x, 0 < KPZInvariance.initialProfile b lam x) ∧ _
  refine ⟨(KPZInvariance.initialProfile b lam).continuous, ?_, ?_⟩
  · intro x
    exact Real.exp_pos _
  · intro a ha
    exact ((hf.2.2 a ha).lintegral_lt_top)

/-- Rational Gaussian precision tests characterize the profile domain; compare
`brownian_tilt_initial_data_provider`. -/
theorem measurableSet_brownian_profile_domain (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) := by
  classical
  let F : ℝ → C(ℝ, ℝ) → ℝ≥0∞ := fun a b =>
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) *
      KPZInvariance.initialProfile b lam x)
  have hF (a : ℝ) : Measurable (F a) := by
    have hc : Continuous (fun p : C(ℝ, ℝ) × ℝ =>
        Real.exp (-(a * p.2 ^ 2)) * Real.exp (p.1 p.2 + lam * p.2)) := by
      fun_prop
    exact hc.measurable.ennreal_ofReal.lintegral_prod_right'
  have heq : brownianProfileDomain lam =
      ⋂ q : {q : ℚ // 0 < (q : ℝ)}, {b | F q b < ∞} := by
    ext b
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hb q
      exact hb.2.2 q q.2
    · intro hb
      refine ⟨(KPZInvariance.initialProfile b lam).continuous, ?_, ?_⟩
      · intro x
        exact Real.exp_pos _
      · intro a ha
        obtain ⟨q, hq0, hqa⟩ := exists_rat_btwn ha
        have hle : F a b ≤ F q b := by
          apply lintegral_mono
          intro x
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg x]
        exact hle.trans_lt (hb ⟨q, hq0⟩)
  rw [heq]
  exact MeasurableSet.iInter fun q => measurableSet_lt (hF q) measurable_const

/-- The domain has full Brownian measure, by `brownian_tilt_initial_data_provider`. -/
theorem brownian_profile_domain_measure_one
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Q (brownianProfileDomain lam) = 1 := by
  -- Convert the almost sure domain event to its measure.
  rw [← measure_univ (μ := Q)]
  exact (ae_mem_iff_measure_eq (measurableSet_brownian_profile_domain lam).nullMeasurableSet).mp
    (brownian_profile_domain_ae Q hQ lam)

/-- Normalization of profiles is measurable by rational state evaluations,
using `AppendixCExtension.measurable_state_iff`. -/
theorem measurable_brownian_normalized_profile (lam : ℝ) :
    Measurable (fun b : brownianProfileDomain lam =>
      AppendixCExtension.normalize
        ⟨fun x => KPZInvariance.initialProfile b.1 lam x, b.2⟩) := by
  apply (AppendixCExtension.measurable_state_iff _).mpr
  intro q
  -- Both numerator and denominator are evaluations of the continuous path.
  change Measurable (fun b : brownianProfileDomain lam =>
    Real.exp (b.1 (q : ℝ) + lam * q) / Real.exp (b.1 0 + lam * 0))
  exact ((((ContinuousMap.measurable_eval (q : ℝ)).comp measurable_subtype_coe).add_const _).exp).div
    ((((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe).add_const _).exp)

/-- The literal normalized Brownian state law is a probability measure, using
`brownian_tilt_initial_data_provider` and the measurable domain embedding. -/
theorem brownian_state_law_probability
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    IsProbabilityMeasure (brownianStateLaw Q lam) := by
  -- Restrict Q to its full-measure domain, then map to normalized states.
  have he := MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)
  have hae : ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) := by
    filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
    exact ⟨⟨b, hb⟩, rfl⟩
  let : IsProbabilityMeasure (Measure.comap
      (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q) :=
    he.isProbabilityMeasure_comap hae
  unfold brownianStateLaw
  infer_instance

/-- At time zero the state law is preserved by `AppendixCExtension.sols_initial`. -/
theorem brownian_state_law_invariant_zero
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Measure.map (fun z : AppendixCExtension.Sample M × AppendixCExtension.State =>
      AppendixCExtension.sols M 0 ⟨0, le_rfl⟩ z.1 z.2)
      ((AppendixCExtension.sampleProbability M).prod (brownianStateLaw Q lam)) =
        brownianStateLaw Q lam := by
  -- The initial evolution is the second projection of the product law.
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let := brownian_state_law_probability Q hQ lam
  simp only [AppendixCExtension.sols_initial]
  change Measure.map Prod.snd _ = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The regular-sample and full Brownian-domain inclusions carry the exact
product law, by `sample_probability_provider` and `brownian_tilt_initial_data_provider`. -/
theorem brownian_sample_domain_product_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Measure.map (fun z : AppendixCExtension.Sample M × brownianProfileDomain lam =>
      (z.1.1, z.2.1))
      ((AppendixCExtension.sampleProbability M).prod
        (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q)) =
      M.probability.prod Q := by
  -- The subtype embedding carries the restricted law back to Q.
  have hdomain : Measure.map (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ))
      (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q) = Q := by
    rw [map_comap_subtype_coe (measurableSet_brownian_profile_domain lam),
      Measure.restrict_eq_self_of_ae_mem (brownian_profile_domain_ae Q hQ lam)]
  -- The product of the two inclusion maps preserves the product measure.
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let := (MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
    (show ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) from by
      filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
      exact ⟨⟨b, hb⟩, rfl⟩)
  calc
    _ = (Measure.map (Subtype.val : AppendixCExtension.Sample M → Ω)
        (AppendixCExtension.sampleProbability M)).prod
        (Measure.map (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ))
          (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q)) := by
            symm
            exact Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe
    _ = M.probability.prod Q := by rw [(AppendixCExtension.sample_probability_provider M).2.2.1, hdomain]

/-- `finite_start_spatial_brownian_law_provider`: after anchoring at zero and
exponentiating, the entire finite-start profile has the Brownian profile law. -/
theorem brownian_restart_anchored_profile_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    ∃ U : BrownianStartSample Ω → BrownianStartSolution, Measurable U ∧
      (∀ᵐ p ∂M.probability.prod Q,
        is_brownian_start_solution (M.green p.1) p.2 lam 0 (U p)) ∧
      ∀ t : ℝ, ∀ ht : 0 ≤ t,
        IdentDistrib
          (fun p x => Real.exp (finiteStartSpatialIncrements 0 t ht (U p) (0, x)))
          (fun p : BrownianStartSample Ω => fun x =>
            Real.exp (p.2 x - p.2 0 + lam * x))
          (M.probability.prod Q) (M.probability.prod Q) := by
  let := M.isProbability
  have hd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q (fun b => b)).mp hQ
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider
    M.probability M.noise M.whiteNoise M.green M.rnField Q hd
  let U : BrownianStartSample Ω → BrownianStartSolution := V (0, lam)
  have hUm : Measurable U := hVm.comp (measurable_const.prodMk measurable_id)
  refine ⟨U, hUm, hV 0 lam, ?_⟩
  intro t ht
  -- Apply the restart theorem to the supplied physical Green field.
  have hrestart := finite_start_spatial_brownian_law_provider M.probability M.noise
    M.whiteNoise M.green M.rnField Q hd lam 0 t ht U (hV 0 lam)
  -- Anchoring, exponentiation, and all spatial evaluations form one measurable map.
  let E : C(ℝ × ℝ, ℝ) → (ℝ → ℝ) := fun f x => Real.exp (f (0, x))
  have hE : Measurable E := by
    apply Measurable.of_eval
    intro x
    exact ((ContinuousMap.measurable_eval (0, x)).exp)
  have h := hrestart.comp hE
  convert h using 1
  · rfl
  · funext p x
    change Real.exp (p.2 x - p.2 0 + lam * x) =
      Real.exp (p.2 x - p.2 0 + lam * (x - 0))
    rw [sub_zero]

/-- `NEind`: normalizing an initial profile scales every positive-time physical
solution by the inverse of its initial value at zero. -/
theorem physical_solution_normalize_scale
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S t : ℝ) (ht : S < t) (ω : Ω) (f : AppendixCExtension.Profile) (x : ℝ) :
    AppendixCExtension.physicalSolution M S ⟨t, ht.le⟩ ω
        (AppendixCExtension.normalize f).1 x =
      (ENNReal.ofReal (f.1 0))⁻¹ *
        AppendixCExtension.physicalSolution M S ⟨t, ht.le⟩ ω f x := by
  -- Normalizing the initial density multiplies its measure by the same constant.
  have hd : AppendixCExtension.density (AppendixCExtension.normalize f).1 =
      (ENNReal.ofReal (f.1 0))⁻¹ • AppendixCExtension.density f := by
    change volume.withDensity (fun y => ENNReal.ofReal (f.1 y / f.1 0)) =
      (ENNReal.ofReal (f.1 0))⁻¹ • volume.withDensity (fun y => ENNReal.ofReal (f.1 y))
    rw [← withDensity_smul _ f.2.1.measurable.ennreal_ofReal]
    congr 1
    funext y
    rw [ENNReal.ofReal_div_of_pos (f.2.2.1 0)]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  -- The superposition integral is linear in its initial measure.
  simp only [AppendixCExtension.physicalSolution, dite_eq_left ht, hd,
    GreensCDRP.superposition, lintegral_smul_measure, smul_eq_mul]

/-- `brownianStartValue_solution` and `physical_solution_normalize_scale` identify
the evolved normalized state with the exponential anchored restart increment. -/
theorem brownian_restart_state_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (lam : ℝ) (b : brownianProfileDomain lam) (ω : AppendixCExtension.Sample M)
    (u : BrownianStartSolution)
    (hu : is_brownian_start_solution (M.green ω.1) b.1 lam 0 u)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (AppendixCExtension.sols M 0 ⟨t, ht.le⟩ ω
      (AppendixCExtension.normalize ⟨fun y => KPZInvariance.initialProfile b.1 lam y, b.2⟩)).1.1 x =
      Real.exp (finiteStartSpatialIncrements 0 t ht.le u (0, x)) := by
  let f : AppendixCExtension.Profile := ⟨fun y => KPZInvariance.initialProfile b.1 lam y, b.2⟩
  -- The restart solution is the physical superposition for the unnormalized profile.
  have hv (y : ℝ) : (brownianStartValue 0 u t ht.le y) =
      (AppendixCExtension.physicalSolution M 0 ⟨t, ht.le⟩ ω.1 f y).toReal := by
    have h := brownianStartValue_solution (M.green ω.1) b.1 lam 0 u hu t ht y
    change _ = (if h : (0 : ℝ) < t then
      GreensCDRP.superposition (M.green ω.1) 1 0 t y h (AppendixCExtension.density f)
      else ENNReal.ofReal (f.1 y)).toReal
    rw [dite_eq_left ht]
    exact h.2.2.2.2.2.1
  -- The common positive scaling cancels in the normalized state.
  have hs (y : ℝ) :
      (AppendixCExtension.physicalSolution M 0 ⟨t, ht.le⟩ ω.1
        (AppendixCExtension.normalize f).1 y).toReal =
      (f.1 0)⁻¹ * brownianStartValue 0 u t ht.le y := by
    rw [physical_solution_normalize_scale M 0 t ht ω.1 f y, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (f.2.2.1 0).le, ← hv y]
  have hpos (y : ℝ) : 0 < brownianStartValue 0 u t ht.le y := u.2 _
  change (AppendixCExtension.physicalSolution M 0 ⟨t, ht.le⟩ ω.1
      (AppendixCExtension.normalize f).1 x).toReal /
      (AppendixCExtension.physicalSolution M 0 ⟨t, ht.le⟩ ω.1
      (AppendixCExtension.normalize f).1 0).toReal = _
  rw [hs x, hs 0]
  change (f.1 0)⁻¹ * brownianStartValue 0 u t ht.le x /
      ((f.1 0)⁻¹ * brownianStartValue 0 u t ht.le 0) =
    Real.exp (Real.log (brownianStartValue 0 u t ht.le x) -
      Real.log (brownianStartValue 0 u t ht.le 0))
  rw [Real.exp_sub, Real.exp_log (hpos x), Real.exp_log (hpos 0)]
  field_simp [(f.2.2.1 0).ne', (hpos 0).ne']

/-- Normalizing `KPZInvariance.initialProfile` gives the anchored Brownian
exponential profile, without a pinning assumption. -/
theorem brownian_initial_state_pointwise (lam : ℝ) (b : brownianProfileDomain lam) (x : ℝ) :
    (AppendixCExtension.normalize
      ⟨fun y => KPZInvariance.initialProfile b.1 lam y, b.2⟩).1.1 x =
      Real.exp (b.1 x - b.1 0 + lam * x) := by
  -- Divide the two exponential evaluations and simplify the exponent.
  change Real.exp (b.1 x + lam * x) / Real.exp (b.1 0 + lam * 0) = _
  rw [← Real.exp_sub]
  congr 1
  ring

/-- `brownianStateLaw` is the second marginal of the independent regular sample
and normalized Brownian initial state. -/
theorem brownian_sample_state_product_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Measure.map (fun z : AppendixCExtension.Sample M × brownianProfileDomain lam =>
      (z.1, AppendixCExtension.normalize
        ⟨fun x => KPZInvariance.initialProfile z.2.1 lam x, z.2.2⟩))
      ((AppendixCExtension.sampleProbability M).prod
        (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q)) =
      (AppendixCExtension.sampleProbability M).prod (brownianStateLaw Q lam) := by
  -- Map the independent product through the measurable normalized profile.
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let := (MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
    (show ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) from by
      filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
      exact ⟨⟨b, hb⟩, rfl⟩)
  change _ = (AppendixCExtension.sampleProbability M).prod (Measure.map _ _)
  have h := (Measure.map_prod_map (AppendixCExtension.sampleProbability M)
      (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q)
      measurable_id (measurable_brownian_normalized_profile lam)).symm
  rw [Measure.map_id] at h
  convert h using 1
  congr 1

/-- `finite_start_spatial_brownian_law_provider` preserves the literal normalized
Brownian state law under the physical evolution at every nonnegative time. -/
theorem brownian_state_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) ∧ Q (brownianProfileDomain lam) = 1 ∧
    IsProbabilityMeasure (brownianStateLaw Q lam) ∧
    AppendixCExtension.is_invariant_initial M (brownianStateLaw Q lam) := by
  refine ⟨measurableSet_brownian_profile_domain lam,
    brownian_profile_domain_measure_one Q hQ lam, brownian_state_law_probability Q hQ lam, ?_⟩
  intro t ht
  by_cases hz : t = 0
  · subst t
    exact brownian_state_law_invariant_zero M Q hQ lam
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  let D := Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q
  let A := (AppendixCExtension.sampleProbability M).prod D
  let E : AppendixCExtension.Sample M × brownianProfileDomain lam → BrownianStartSample Ω :=
    fun z => (z.1.1, z.2.1)
  let N : brownianProfileDomain lam → AppendixCExtension.State := fun b =>
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 lam x, b.2⟩
  let J : AppendixCExtension.Sample M × brownianProfileDomain lam →
      AppendixCExtension.Sample M × AppendixCExtension.State := fun z => (z.1, N z.2)
  let V : AppendixCExtension.Sample M × AppendixCExtension.State → AppendixCExtension.State :=
    fun z => AppendixCExtension.sols M 0 ⟨t, ht⟩ z.1 z.2
  have hE : Measurable E := measurable_fst.subtype_coe.prodMk measurable_snd.subtype_coe
  have hN : Measurable N := measurable_brownian_normalized_profile lam
  have hJ : Measurable J := measurable_fst.prodMk (hN.comp measurable_snd)
  have hV : Measurable V := ((AppendixCExtension.readouts_measurable_provider M).1 0).2 ⟨t, ht⟩
  have hE_map : Measure.map E A = M.probability.prod Q := brownian_sample_domain_product_law M Q hQ lam
  have hJ_map : Measure.map J A = (AppendixCExtension.sampleProbability M).prod (brownianStateLaw Q lam) :=
    brownian_sample_state_product_law M Q hQ lam
  have hEP : MeasurePreserving E A (M.probability.prod Q) := ⟨hE, hE_map⟩
  obtain ⟨U, _, hU, hrestart⟩ := brownian_restart_anchored_profile_law M Q hQ lam
  -- Rational evaluations are a measurable embedding of the continuous state.
  let R : AppendixCExtension.State → ℚ → ℝ := fun f q => f.1.1 (q : ℝ)
  have hRm : Measurable R := by
    apply Measurable.of_eval
    intro q
    exact AppendixCExtension.continuous_profile_value_provider.measurable.comp
      (continuous_subtype_val.measurable.prodMk measurable_const)
  have hRi : Function.Injective R := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact Rat.denseRange_cast.induction_on x (isClosed_eq f.1.2.1 g.1.2.1)
      (fun q => congrFun h q)
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  have hR : MeasurableEmbedding R := hRm.measurableEmbedding hRi
  -- The restart law is pushed forward as one rational-coordinate vector.
  let K : (ℝ → ℝ) → (ℚ → ℝ) := fun f q => f q
  have hK : Measurable K := by
    apply Measurable.of_eval
    intro q
    exact measurable_pi_apply (q : ℝ)
  have hdist := (hrestart t ht).comp hK
  let F : BrownianStartSample Ω → ℚ → ℝ := fun p q =>
    Real.exp (finiteStartSpatialIncrements 0 t ht (U p) (0, (q : ℝ)))
  let G : BrownianStartSample Ω → ℚ → ℝ := fun p q =>
    Real.exp (p.2 (q : ℝ) - p.2 0 + lam * q)
  have hFG : Measure.map F (M.probability.prod Q) = Measure.map G (M.probability.prod Q) := hdist.map_eq
  have hFm : AEMeasurable F (M.probability.prod Q) := hdist.aemeasurable_fst
  have hGm : AEMeasurable G (M.probability.prod Q) := hdist.aemeasurable_snd
  have hU' : ∀ᵐ z ∂A, is_brownian_start_solution (M.green z.1.1) z.2.1 lam 0 (U (E z)) :=
    hEP.quasiMeasurePreserving.ae hU
  -- The physical state and Brownian initial state have those same vectors.
  have hFV : (fun z => R (V (J z))) =ᵐ[A] (F ∘ E) := by
    filter_upwards [hU'] with z hzU
    funext q
    exact brownian_restart_state_pointwise M lam z.2 z.1 (U (E z)) hzU t htpos q
  have hGN : (fun z => R (N z.2)) = (G ∘ E) := by
    funext z q
    exact brownian_initial_state_pointwise lam z.2 q
  have hcoords : Measure.map (fun z => R (V (J z))) A = Measure.map (fun z => R (N z.2)) A := by
    rw [Measure.map_congr hFV, hGN]
    rw [← AEMeasurable.map_map_of_aemeasurable (hE_map ▸ hFm) hE.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (hE_map ▸ hGm) hE.aemeasurable,
      hE_map, hFG]
  -- Equality of the joint coordinate law gives equality of state measures.
  apply hR.map_injective
  rw [← hJ_map, Measure.map_map hV hJ, Measure.map_map hRm (hV.comp hJ)]
  have hinit : brownianStateLaw Q lam = Measure.map (fun z => N z.2) A := by
    change brownianStateLaw Q lam = Measure.map (N ∘ Prod.snd) A
    rw [← Measure.map_map hN measurable_snd]
    let := (AppendixCExtension.sample_probability_provider M).2.1
    let := (MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
      (show ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) from by
        filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
        exact ⟨⟨b, hb⟩, rfl⟩)
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  rw [hinit]
  change _ = Measure.map R (Measure.map (N ∘ Prod.snd) A)
  rw [Measure.map_map hRm (hN.comp measurable_snd)]
  exact hcoords

end KPZErgodicity

end
