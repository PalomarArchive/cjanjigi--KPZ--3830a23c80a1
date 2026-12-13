module

public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartJointFutureLaw
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartSpatialBrownianLaw
public import KPZErgodicity.Main.Green.StationaryMeanMoments

@[expose] public section

/-! # Interfaces for the stationary Brownian mean calculation

Source labels: `SHE`, `f-la`, `NEind`, `def:bS`, and `lm:stat`.
This module supplies the pinned spatial law, the tested-mass law and additive
height means for lane B step 4. The common solution carrier and physical
relation are imported from BrownianStart; their approved definitions are not
duplicated here. The short-time derivative and its calibration remain open.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- At its starting time the physical height is the prescribed Brownian
height plus its tilt; `f-la`, `NEind`. -/
theorem brownian_start_initial_height
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam S : ℝ) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z B lam S u) (x : ℝ) :
    Real.log (brownianStartValue S u S le_rfl x) = B x + lam * x := by
  -- The physical relation fixes the positive initial value before taking log.
  change Real.log (u.1 (⟨S - S, sub_nonneg.mpr le_rfl⟩, x)) = _
  simp only [sub_self]
  rw [hu.1 x]
  exact Real.log_exp _

/-- The pinned Brownian start has integrable height and zero mean at time
zero; `f-la`, the initial case of the stationary calibration. -/
theorem stationary_brownian_start_initial_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) :
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) 0 le_rfl 0))
      (P.prod BM) ∧
      (∫ p, Real.log (brownianStartValue 0 (U p) 0 le_rfl 0) ∂P.prod BM) = 0 := by
  -- Brownian pinning is transported to the same product sample as the solution.
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : (fun p => Real.log (brownianStartValue 0 (U p) 0 le_rfl 0))
      =ᵐ[P.prod BM] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU, (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae hpin]
      with p hp hB
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (U p) hp 0, hB,
      mul_zero, add_zero]
  exact ⟨(integrable_const (0 : ℝ)).congr hzero.symm,
    integral_eq_zero_of_ae hzero⟩

/-- The measurable physical solution required by the stationary mean exists,
has measurable height readouts at every time, and satisfies its time-zero
mean formula; `SHE`, `f-la`, `NEind`. -/
theorem exists_measurable_stationary_brownian_start
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ U : BrownianStartSample Ω → BrownianStartSolution,
      Measurable U ∧
      (∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) ∧
      (∀ t : Set.Ici (0 : ℝ),
        Measurable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 0))) ∧
      Integrable (fun p => Real.log (brownianStartValue 0 (U p) 0 le_rfl 0))
        (P.prod BM) ∧
      (∫ p, Real.log (brownianStartValue 0 (U p) 0 le_rfl 0) ∂P.prod BM) = 0 := by
  -- Specialize the accepted jointly measurable family to start and tilt zero.
  obtain ⟨V, hVm, hV⟩ :=
    exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  have hU : Measurable (V (0, 0)) :=
    hVm.comp (measurable_const.prodMk measurable_id)
  have hphysical := hV 0 0
  have hinitial := stationary_brownian_start_initial_mean P Z BM hBM (V (0, 0)) hphysical
  exact ⟨V (0, 0), hU, hphysical,
    fun t => measurable_brownian_start_log_value _ hU 0 t t.2 0, hinitial⟩

/-- The pinned continuous spatial height profile at a deterministic time has
the original Brownian law; `lm:stat`, the spatial-law input to the tested mass.
The normalization subtracts the physical height at zero. -/
theorem stationary_brownian_start_pinned_profile_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) :
    IdentDistrib
      (fun p => (⟨fun x => Real.log (brownianStartValue 0 (U p) t t.2 x) -
          Real.log (brownianStartValue 0 (U p) t t.2 0),
        ((U p).1.continuous.comp (by fun_prop)).log (fun x => ((U p).2 _).ne')
          |>.sub continuous_const⟩ : C(ℝ, ℝ)))
      (fun B : C(ℝ, ℝ) => B) (P.prod BM) BM := by
  -- Restrict the accepted two-endpoint spatial law to increments from zero.
  let E : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun f =>
    ⟨fun x => f (0, x), f.continuous.comp (by fun_prop)⟩
  have hE : Measurable E := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ContinuousMap.measurable_eval (0, x)
  have hlaw := (finite_start_spatial_brownian_law
    P W hW Z hZ BM hBM 0 0 t t.2 U hU).comp hE
  -- Pinning removes the random basepoint value from the Brownian side.
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hrhs : (fun p : BrownianStartSample Ω => E (brownianSpatialIncrements p.2 0))
      =ᵐ[P.prod BM] (fun p => p.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae hpin]
      with p hp
    apply ContinuousMap.ext
    intro x
    change p.2 x - p.2 0 + 0 * (x - 0) = p.2 x
    rw [hp, sub_zero, zero_mul, add_zero]
  have hsnd : IdentDistrib (fun p : BrownianStartSample Ω => p.2)
      (fun B : C(ℝ, ℝ) => B) (P.prod BM) BM := by
    exact ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable,
      by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
        exact Measure.map_id.symm⟩
  exact hlaw.trans ((IdentDistrib.of_ae_eq hlaw.aemeasurable_snd hrhs).trans hsnd)

/-- A positive exponentially decaying test has finite, strictly positive
initial Brownian mass; `SHE`, the domain of the tested-mass calculation. -/
theorem brownian_initial_tested_mass_domain
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x)
    (a C : ℝ) (ha : 0 < a) (hφ : ∀ x, |φ x| ≤ C * Real.exp (-a * |x|)) :
    ∀ᵐ B ∂BM, Integrable (fun x => φ x * Real.exp (B x)) ∧
      0 < ∫ x, φ x * Real.exp (B x) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  -- Brownian sublinearity leaves half of the deterministic test decay.
  filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider BM
    (fun _ : Unit => fun B => B) (fun _ => hb.1) (fun _ => hb.2.1)] with B hB
  obtain ⟨A, _, hA⟩ := (hB (a / 2) (half_pos ha)).2
  have hi := StationaryMean.integrable_test_mul_exp_of_linear_envelope
    φ B a (a / 2) C A (half_lt_self ha) hφ
    (fun x => (le_abs_self (B x)).trans (hA () x))
  -- Continuity and positivity on a neighbourhood give positive total mass.
  exact ⟨hi, integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hi
    (fun x => (mul_pos (hφpos x) (Real.exp_pos _)).le)
    (x := 0) (mul_pos (hφpos 0) (Real.exp_pos _)).ne'⟩

/-- Gaussian exponential moments justify spatial Fubini for Brownian tested
exponentials whenever the test decay exceeds half the squared parameter;
`f-la`, the initial-moment step of the stationary calibration. -/
theorem brownian_tested_exponential_integrable
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφnonneg : ∀ x, 0 ≤ φ x)
    (a C r : ℝ) (hr : r ^ 2 / 2 < a)
    (hφ : ∀ x, |φ x| ≤ C * Real.exp (-a * |x|)) :
    Integrable (fun v : C(ℝ, ℝ) × ℝ => φ v.2 * Real.exp (r * v.1 v.2))
      (BM.prod volume) ∧
    Integrable (fun B : C(ℝ, ℝ) => ∫ x, φ x * Real.exp (r * B x)) BM ∧
    Integrable (fun x => φ x * Real.exp (r ^ 2 * |x| / 2)) ∧
    (∫ B, (∫ x, φ x * Real.exp (r * B x)) ∂BM) =
      ∫ x, φ x * Real.exp (r ^ 2 * |x| / 2) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  have hmom (x : ℝ) := hb.integrable_exp_mul_eval_provider r x
  -- The Gaussian variance at x is |x|, leaving a strictly positive decay gap.
  have hdet : Integrable (fun x => φ x * Real.exp (r ^ 2 * |x| / 2)) :=
    StationaryMean.integrable_test_mul_exp_of_linear_envelope
      φ ⟨fun x => r ^ 2 * |x| / 2, by fun_prop⟩ a (r ^ 2 / 2) C 0 hr hφ
      (fun x => by change r ^ 2 * |x| / 2 ≤ 0 + r ^ 2 / 2 * |x|; linarith only)
  have hjoint : Measurable (fun v : ℝ × C(ℝ, ℝ) => φ v.1 * Real.exp (r * v.2 v.1)) :=
    (φ.continuous.measurable.comp measurable_fst).mul
      ((continuous_eval.measurable.comp measurable_swap).const_mul r).exp
  have hnorm (x : ℝ) : (∫ B, ‖φ x * Real.exp (r * B x)‖ ∂BM) =
      φ x * Real.exp (r ^ 2 * |x| / 2) := by
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφnonneg x),
      abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul, (hmom x).2]
  -- Fubini uses integrability of the norm, not only pointwise finite sections.
  have hprod : Integrable (fun v : ℝ × C(ℝ, ℝ) => φ v.1 * Real.exp (r * v.2 v.1))
      (volume.prod BM) := by
    apply (integrable_prod_iff hjoint.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ (fun x => (hmom x).1.const_mul (φ x)),
      hdet.congr (ae_of_all _ (fun x => (hnorm x).symm))⟩
  refine ⟨hprod.swap, hprod.integral_prod_right, hdet, ?_⟩
  calc
    (∫ B, (∫ x, φ x * Real.exp (r * B x)) ∂BM) =
        ∫ x, ∫ B, φ x * Real.exp (r * B x) ∂BM := integral_integral_swap hprod.swap
    _ = ∫ x, φ x * Real.exp (r ^ 2 * |x| / 2) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul, (hmom x).2]

/-- The tested mass divided by the height at zero has the initial Brownian
mass law; `lm:stat`, `SHE`, stationary calibration. All spatial integrals are
finite and strictly positive before their logarithms are compared. -/
theorem stationary_brownian_start_tested_mass_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x)
    (a C : ℝ) (ha : 0 < a) (hφ : ∀ x, |φ x| ≤ C * Real.exp (-a * |x|)) :
    (∀ᵐ B ∂BM, Integrable (fun x => φ x * Real.exp (B x)) ∧
      0 < ∫ x, φ x * Real.exp (B x)) ∧
    (∀ᵐ p ∂P.prod BM,
      Integrable (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) ∧
      0 < ∫ x, φ x * brownianStartValue 0 (U p) t t.2 x) ∧
    IdentDistrib
      (fun p => Real.log (∫ x, φ x * brownianStartValue 0 (U p) t t.2 x) -
        Real.log (brownianStartValue 0 (U p) t t.2 0))
      (fun B : C(ℝ, ℝ) => Real.log (∫ x, φ x * Real.exp (B x)))
      (P.prod BM) BM := by
  have hinitial := brownian_initial_tested_mass_domain BM hBM φ hφpos a C ha hφ
  have hlaw := stationary_brownian_start_pinned_profile_law P W hW Z hZ BM hBM U hU t
  let H (p : BrownianStartSample Ω) : C(ℝ, ℝ) :=
    ⟨fun x => Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0),
      ((U p).1.continuous.comp (by fun_prop)).log (fun x => ((U p).2 _).ne')
        |>.sub continuous_const⟩
  change IdentDistrib H (fun B => B) (P.prod BM) BM at hlaw
  -- The domain of the spatial integral is a measurable property of the path.
  have hjoint : Measurable (fun v : C(ℝ, ℝ) × ℝ => φ v.2 * Real.exp (v.1 v.2)) :=
    (φ.continuous.measurable.comp measurable_snd).mul continuous_eval.measurable.exp
  have hdomain : MeasurableSet {B : C(ℝ, ℝ) |
      Integrable (fun x => φ x * Real.exp (B x))} := by
    have heq : {B : C(ℝ, ℝ) | Integrable (fun x => φ x * Real.exp (B x))} =
        {B : C(ℝ, ℝ) | (∫⁻ x, ‖φ x * Real.exp (B x)‖ₑ) < ⊤} := by
      ext B
      exact and_iff_right (show AEStronglyMeasurable
        (fun x => φ x * Real.exp (B x)) volume from (by fun_prop : Continuous
          (fun x => φ x * Real.exp (B x))).aestronglyMeasurable)
    rw [heq]
    have hm : Measurable (fun B : C(ℝ, ℝ) =>
        ∫⁻ x : ℝ, ‖φ x * Real.exp (B x)‖ₑ) := hjoint.enorm.lintegral_prod_right'
    exact measurableSet_lt hm measurable_const
  have hnormalized : ∀ᵐ p ∂P.prod BM,
      Integrable (fun x => φ x * Real.exp (H p x)) :=
    hlaw.symm.ae_snd hdomain (hinitial.mono fun _ h => h.1)
  have hvaluepos (p : BrownianStartSample Ω) (x : ℝ) :
      0 < brownianStartValue 0 (U p) t t.2 x := (U p).2 _
  -- Positive physical values identify the exponential of each log increment.
  have hexp (p : BrownianStartSample Ω) (x : ℝ) :
      Real.exp (H p x) = brownianStartValue 0 (U p) t t.2 x /
        brownianStartValue 0 (U p) t t.2 0 := by
    change Real.exp (Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)) = _
    rw [Real.exp_sub, Real.exp_log (hvaluepos p x), Real.exp_log (hvaluepos p 0)]
  have hmass : ∀ᵐ p ∂P.prod BM,
      Integrable (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) ∧
      0 < ∫ x, φ x * brownianStartValue 0 (U p) t t.2 x := by
    filter_upwards [hnormalized] with p hp
    have heq : (fun x => φ x * Real.exp (H p x) *
        brownianStartValue 0 (U p) t t.2 0) =
        (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) := by
      funext x
      rw [hexp p x, ← mul_div_assoc, div_mul_cancel₀ _ (hvaluepos p 0).ne']
    have hi : Integrable (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) :=
      heq ▸ hp.mul_const _
    have hc : Continuous (fun x => φ x * brownianStartValue 0 (U p) t t.2 x) :=
      φ.continuous.mul ((U p).1.continuous.comp (by fun_prop))
    exact ⟨hi, integral_pos_of_integrable_nonneg_nonzero hc hi
      (fun x => (mul_pos (hφpos x) (hvaluepos p x)).le)
      (x := 0) (mul_pos (hφpos 0) (hvaluepos p 0)).ne'⟩
  -- Apply the same measurable mass readout to both sides of the path law.
  have hreadout : Measurable (fun B : C(ℝ, ℝ) =>
      Real.log (∫ x, φ x * Real.exp (B x))) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable.log
  have htest := hlaw.comp hreadout
  have hlog : (fun p => Real.log (∫ x, φ x * Real.exp (H p x))) =ᵐ[P.prod BM]
      (fun p => Real.log (∫ x, φ x * brownianStartValue 0 (U p) t t.2 x) -
        Real.log (brownianStartValue 0 (U p) t t.2 0)) := by
    filter_upwards [hmass] with p hp
    have heq : (fun x => φ x * Real.exp (H p x)) =
        (fun x => (φ x * brownianStartValue 0 (U p) t t.2 x) /
          brownianStartValue 0 (U p) t t.2 0) := by
      funext x
      rw [hexp p x, ← mul_div_assoc]
    rw [heq, integral_div, Real.log_div hp.2.ne' (hvaluepos p 0).ne']
  exact ⟨hinitial, hmass,
    (IdentDistrib.of_ae_eq htest.aemeasurable_fst hlog).symm.trans htest⟩


/-- A fresh Brownian start has a height law depending only on elapsed time;
`lm:stat`, the time-translation step in stationary additivity. The Brownian
path remains independent of the Green slice throughout the comparison. -/
theorem fresh_brownian_start_height_time_shift_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (s r : ℝ) (hr : 0 < r)
    (VS V0 : BrownianStartSample Ω → BrownianStartSolution)
    (hVS : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 s (VS p))
    (hV0 : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V0 p)) :
    IdentDistrib
      (fun p => Real.log (brownianStartValue s (VS p) (s + r)
        (le_add_of_nonneg_right hr.le) 0))
      (fun p => Real.log (brownianStartValue 0 (V0 p) r hr.le 0))
      (P.prod BM) (P.prod BM) := by
  let K (a : ℝ) (ω : Ω) : C(ℝ, ℝ) :=
    ⟨fun y => Z ω (⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩, 1),
      (Z ω).continuous.comp (by fun_prop)⟩
  have hKm (a : ℝ) : Measurable (K a) :=
    (ContinuousMap.continuous_precomp
      (⟨fun y => ((⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩ :
        ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ)), by fun_prop⟩ :
        C(ℝ, ↥GreensCDRP.timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
  have hslice : IdentDistrib (K s) (K 0) P P := by
    simpa only [K, zero_add] using
      StationaryMean.green_source_slice_time_shift_law P W hW Z hZ s r hr
  -- Adjoin the same independent Brownian coordinate to the shifted Green law.
  have hpair := StationaryMean.identDistrib_prod_snd P BM (K s) (K 0) (hKm s) (hKm 0) hslice
  have hkernel : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ =>
      GreensCDRP.heat r (0 - v.2) * v.1.1 v.2 * Real.exp (v.1.2 v.2)) := by
    have hm1 : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.1 v.2) :=
      continuous_eval.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hm2 : Measurable (fun v : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ => v.1.2 v.2) :=
      continuous_eval.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((GreensCDRP.HeatKernel.continuous_heat_space r).measurable.comp
      (measurable_const.sub measurable_snd)).mul hm1).mul hm2.exp
  have hreadout : Measurable (fun v : C(ℝ, ℝ) × C(ℝ, ℝ) =>
      Real.log (∫ y, GreensCDRP.heat r (0 - y) * v.1 y * Real.exp (v.2 y))) :=
    hkernel.stronglyMeasurable.integral_prod_right'.measurable.log
  have htest := hpair.comp hreadout
  -- The physical relation identifies the readout, including its spatial integrability.
  have hphysical (a : ℝ) (V : BrownianStartSample Ω → BrownianStartSolution)
      (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 a (V p)) :
      (fun p => Real.log (∫ y, GreensCDRP.heat r (0 - y) * K a p.1 y * Real.exp (p.2 y)))
        =ᵐ[P.prod BM] (fun p => Real.log (brownianStartValue a (V p) (a + r)
          (le_add_of_nonneg_right hr.le) 0)) := by
    filter_upwards [hV] with p hp
    have hv := brownianStartValue_solution (Z p.1) p.2 0 a (V p) hp (a + r)
      (lt_add_of_pos_right a hr) 0
    apply congrArg Real.log
    rw [hv.2.2.2.2.2.2]
    apply integral_congr_ae
    filter_upwards [] with y
    change GreensCDRP.heat r (0 - y) *
      Z p.1 (⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩, 1) * Real.exp (p.2 y) =
      (GreensCDRP.heat ((a + r) - a) (0 - y) *
        Z p.1 (⟨(a, y, a + r, 0), le_add_of_nonneg_right hr.le⟩, 1)) *
          Real.exp (p.2 y + 0 * y)
    rw [add_sub_cancel_left, zero_mul, add_zero]
  have hleft := hphysical s VS hVS
  have hright := hphysical 0 V0 hV0
  simp only [zero_add] at hright
  exact (IdentDistrib.of_ae_eq htest.aemeasurable_fst hleft).symm.trans
    (htest.trans (IdentDistrib.of_ae_eq htest.aemeasurable_snd hright))

/-- The height increment over a deterministic elapsed interval has the fresh
Brownian-start height law; `lm:stat`, the restart step in stationary additivity. -/
theorem stationary_brownian_start_height_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (r : ℝ) (hr : 0 < r) :
    IdentDistrib
      (fun p => Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 hr.le) 0) -
        Real.log (brownianStartValue 0 (U p) t t.2 0))
      (fun p => Real.log (brownianStartValue 0 (U p) r hr.le 0))
      (P.prod BM) (P.prod BM) := by
  obtain ⟨V, _, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  let VT := V (t, 0)
  have hVT : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 t (VT p) := hV t 0
  -- Evaluate the accepted joint future law at the cut and at its later endpoint.
  have hjoint := finite_start_joint_future_law P W hW Z hZ BM hBM
    0 0 t t.2 U VT hU hVT
  have heval : Measurable (fun a : C(BrownianFutureGreenDomain t, ℝ) ×
      FiniteStartIncrementPath t => a.2
        ((⟨t, le_rfl⟩, 0), (⟨t + r, le_add_of_nonneg_right hr.le⟩, 0))) :=
    (ContinuousMap.measurable_eval _).comp measurable_snd
  have hstep := hjoint.comp heval
  change IdentDistrib
    (fun p => Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 hr.le) 0) -
      Real.log (brownianStartValue 0 (U p) t t.2 0))
    (fun p => Real.log (brownianStartValue t (VT p) (t + r)
        (le_add_of_nonneg_right hr.le) 0) -
      Real.log (brownianStartValue t (VT p) t le_rfl 0)) (P.prod BM) (P.prod BM) at hstep
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hright : (fun p => Real.log (brownianStartValue t (VT p) (t + r)
        (le_add_of_nonneg_right hr.le) 0) - Real.log (brownianStartValue t (VT p) t le_rfl 0))
      =ᵐ[P.prod BM] (fun p => Real.log (brownianStartValue t (VT p) (t + r)
        (le_add_of_nonneg_right hr.le) 0)) := by
    filter_upwards [hVT, (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae hpin]
      with p hp hB
    rw [brownian_start_initial_height (Z p.1) p.2 0 t (VT p) hp 0,
      hB, mul_zero, add_zero, sub_zero]
  -- Time translation identifies the fresh start at the cut with the start at zero.
  exact hstep.trans ((IdentDistrib.of_ae_eq hstep.aemeasurable_snd hright).trans
    (fresh_brownian_start_height_time_shift_law P W hW Z hZ BM t r hr VT U hVT hU))

/-- The integrable stationary Brownian height mean is additive in elapsed
time; `SHE`, `lm:stat`, the first step of the stationary calibration. -/
theorem stationary_brownian_start_mean_add
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t r : Set.Ici (0 : ℝ)) :
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 0)) (P.prod BM) ∧
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) r r.2 0)) (P.prod BM) ∧
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) (t + r)
      (add_nonneg t.2 r.2) 0)) (P.prod BM) ∧
    (∫ p, Real.log (brownianStartValue 0 (U p) (t + r) (add_nonneg t.2 r.2) 0) ∂P.prod BM) =
      (∫ p, Real.log (brownianStartValue 0 (U p) t t.2 0) ∂P.prod BM) +
        (∫ p, Real.log (brownianStartValue 0 (U p) r r.2 0) ∂P.prod BM) := by
  have ht := (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU t 0).1
  have hr := (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU r 0).1
  have htr := (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU
    ⟨t + r, add_nonneg t.2 r.2⟩ 0).1
  refine ⟨ht, hr, htr, ?_⟩
  rcases eq_or_lt_of_le r.2 with hr0 | hrpos
  · -- The pinned initial height supplies the zero-duration case.
    have hzero : r = (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) := Subtype.ext hr0.symm
    subst r
    simp only [add_zero]
    simp only [(stationary_brownian_start_initial_mean P Z BM hBM U hU).2, add_zero]
  · -- Equality of the increment laws passes to their integrable expectations.
    have hmean := (stationary_brownian_start_height_increment_law
      P W hW Z hZ BM hBM U hU t r hrpos).integral_eq
    rw [integral_sub htr ht] at hmean
    linarith only [hmean]

end KPZErgodicity

end
