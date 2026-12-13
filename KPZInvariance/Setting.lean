module

public import GreensCDRP.Topology.CICM.Measure
public import GreensCDRP.MildSolutions.InitialConditionConsequences
public import GreensCDRP.MildSolutions.Provider.SuperpositionMildBGV2
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.Noise.SigmaBasic
public import GreensCDRP.Noise.InitialDatumCompatible
public import KPZInvariance.SettingAux
public import GaussianAnalysis.Isonormal.BrownianIntervals
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.MaximalTail
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import GreensCDRP.Frozen.MildSolutions.BG.HasExponentiallyBoundedInitialMoments
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure
public import GreensCDRP.Frozen.MildSolutions.BG.InitialHeatIntegrable
public import GreensCDRP.Frozen.MildSolutions.BG.IsSuperpositionProcess
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import KPZInvariance.Frozen.BI.K1Setting.InitialFiltration
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K1Setting.Setting

@[expose] public section

/-!
# Brownian initial data and Green superposition

The setting and unit conventions of [BI-2.1], and the Brownian initial
profile and Green superposition of [BI-2.2]. The spatial isonormal
realization, variance-one heat kernel, normalized Green field, ICM/CICM
classes and extended nonnegative superposition use the existing definitions.
The real integral is identified on the common finite, positive event.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

/-! ### [BI-2.1]: units and Brownian interval realization -/

/-- The two accepted centered white-noise predicates agree on the source's
space-time `L²` carrier; [BI-2.1]. -/
theorem isWhiteNoise_iff_isIsonormalProcess_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) :
    GreensCDRP.IsWhiteNoise P W ↔ GaussianAnalysis.IsIsonormalProcess P W := by
  exact Iff.rfl

/-- At positive times the accepted heat kernel is the variance-one density
`p_q`; [BI-2.1], Gu–Quastel (1.3). -/
theorem heat_eq_variance_one_provider (q z : ℝ) (hq : 0 < q) :
    GreensCDRP.heat q z =
      (Real.sqrt (2 * Real.pi * q))⁻¹ * Real.exp (-(z ^ 2) / (2 * q)) := by
  simp only [GreensCDRP.heat, Set.mem_Ioi, hq, Set.indicator_of_mem, mul_one]

/-- The spatial isonormal realization `ζ` of [BI-2.1] is the unique interval
increment isometry on the original probability space. Its full family is
measurable in the completed Brownian sigma-algebra and independent of `W`.
The a.e. identities are separate for each fixed test or pair of endpoints. -/
theorem exists_brownian_interval_realization_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P) :
    ∃! ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ a b : ℝ,
        (ζ (GaussianAnalysis.orientedIntervalTest b -
          GaussianAnalysis.orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
            fun ω => S.B ω b - S.B ω a) ∧
      (∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
        fun ω => S.B ω y) ∧
      GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)) ∧
      Measurable[eventuallyMeasurableSpace
        (MeasurableSpace.comap S.B inferInstance) (ae P)]
        (fun ω h => (ζ h : Ω → ℝ) ω) ∧
      IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P := by
  -- Extend the interval increments on the original space, retaining independence.
  obtain ⟨ζ, hζ⟩ := GaussianAnalysis.exists_brownian_interval_isonormal_indep_provider
    P S.B (fun ω h => S.W h ω) S.brownian.1 S.brownian.2.1
    S.brownian.2.2 S.independent
  refine ⟨ζ, hζ, ?_⟩
  intro η hη
  -- Density of interval tests determines the isometry uniquely.
  apply GaussianAnalysis.linearIsometry_eq_of_orientedIntervalTest_eq_provider
  intro y
  exact Lp.ext ((hη.2.1 y).trans (hζ.2.1 y).symm)

/-! ### [BI-2.2]: Brownian growth and initial-data admissibility -/

/-- Brownian reflection and Borel–Cantelli give the common linear envelope
used in [BI-2.2]; both half-lines share the same finite intercept. -/
theorem brownian_ae_linear_envelope_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) :
    ∀ᵐ ω ∂P, PathLaws.HasTwoSidedLinearEnvelope (fun _ : Unit => S.B ω) 1 := by
  -- Reflection and Borel–Cantelli on both half-lines give a shared intercept.
  filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider P
    (fun _ : Unit => S.B) (fun _ => S.brownian.1) (fun _ => S.brownian.2.1)]
    with ω hω
  exact (hω 1 zero_lt_one).2

/-- The Brownian input of [BI-2.2] is pinned, positive and continuous, has
every Gaussian-weighted integrability condition, and defines a locally finite
nonzero measure in ICM. All spatial parameters follow one common event. -/
theorem initialProfile_ae_admissible_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    ∀ᵐ ω ∂P,
      initialProfile (S.B ω) lam 0 = 1 ∧
      (∀ y : ℝ, 0 < initialProfile (S.B ω) lam y) ∧
      (initialProfile (S.B ω) lam : ℝ → ℝ) ∈ GreensCDRP.cicm ∧
      GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam) ∈ GreensCDRP.icm ∧
      IsLocallyFiniteMeasure
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) ∧
      ∀ a : ℝ, 0 < a →
        Integrable (fun y => Real.exp (-(a * y ^ 2)) * initialProfile (S.B ω) lam y)
          (volume : Measure ℝ) := by
  -- Use one Brownian envelope event for every Gaussian weight and spatial point.
  filter_upwards [brownian_ae_linear_envelope_provider P S,
    S.brownian.aemeasurable_and_zero_provider.2] with ω henv hzero
  obtain ⟨A, _, hA⟩ := henv
  have hpos (y : ℝ) : 0 < initialProfile (S.B ω) lam y := Real.exp_pos _
  have hint (a : ℝ) (ha : 0 < a) :
      Integrable (fun y => Real.exp (-(a * y ^ 2)) * initialProfile (S.B ω) lam y)
        (volume : Measure ℝ) := by
    apply integrable_gaussian_exp_of_linear_envelope
      ⟨fun y => S.B ω y + lam * y,
        (S.B ω).continuous.add (continuous_const.mul continuous_id)⟩
      A (1 + |lam|) _ a ha
    intro y
    have hb := (le_abs_self (S.B ω y)).trans (hA () y)
    have hl := (le_abs_self (lam * y)).trans_eq (abs_mul lam y)
    change S.B ω y + lam * y ≤ A + (1 + |lam|) * |y|
    nlinarith only [hb, hl]
  have hc : (initialProfile (S.B ω) lam : ℝ → ℝ) ∈ GreensCDRP.cicm :=
    ⟨(initialProfile (S.B ω) lam).continuous, hpos,
      fun a ha => (hint a ha).lintegral_lt_top⟩
  have hμ : GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam) ∈
      GreensCDRP.icm := GreensCDRP.cicm_withDensity_mem_icm ⟨_, hc⟩
  have : IsFiniteMeasureOnCompacts
      (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) :=
    GreensCDRP.isFiniteMeasureOnCompacts_of_lintegral_exp_lt_top (hμ.2 1 zero_lt_one)
  refine ⟨?_, hpos, hc, hμ, inferInstance, hint⟩
  change Real.exp (S.B ω 0 + lam * 0) = 1
  rw [hzero, mul_zero, add_zero, Real.exp_zero]

/-- The exact positive moments of `f_λ` and their spatial exponential bound;
[BI-2.2]. The moment order is any positive real, as required by the BG class. -/
theorem initialProfile_moment_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (lam p y : ℝ) (hp : 0 < p) :
    Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P ∧
      (∫ ω, (initialProfile (S.B ω) lam y) ^ p ∂P) =
        Real.exp (p * lam * y + p ^ 2 * |y| / 2) ∧
      (∫ ω, (initialProfile (S.B ω) lam y) ^ p ∂P) ≤
        Real.exp ((p * |lam| + p ^ 2 / 2) * |y|) := by
  -- The one-point Gaussian exponential formula gives the exact moment.
  have heq (ω : Ω) : (initialProfile (S.B ω) lam y) ^ p =
      Real.exp (p * lam * y) * Real.exp (p * S.B ω y) := by
    change (Real.exp (S.B ω y + lam * y)) ^ p = _
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hg := S.brownian.integrable_exp_mul_eval_provider p y
  have hi : Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P := by
    simp_rw [heq]
    exact hg.1.const_mul _
  have hm : (∫ ω, (initialProfile (S.B ω) lam y) ^ p ∂P) =
      Real.exp (p * lam * y + p ^ 2 * |y| / 2) := by
    simp_rw [heq]
    rw [integral_const_mul, hg.2, ← Real.exp_add]
  refine ⟨hi, hm, ?_⟩
  -- Bound the deterministic drift by its absolute value.
  rw [hm]
  apply Real.exp_le_exp.mpr
  have hl : lam * y ≤ |lam| * |y| := (le_abs_self _).trans_eq (abs_mul lam y)
  have hpl := mul_le_mul_of_nonneg_left hl hp.le
  nlinarith only [hpl]

/-- The Brownian profile satisfies the accepted BG moment condition in
[BI-2.2]. The displayed supremum uses the source's explicit choice
`a_p = 1 + p|λ| + p²/2`, after choosing `p` and before the spatial variable. -/
theorem initialProfile_hasExponentiallyBoundedInitialMoments_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (lam : ℝ) :
    GreensCDRP.HasExponentiallyBoundedInitialMoments P
      (fun ω => initialProfile (S.B ω) lam) ∧
      ∀ p : ℝ, 0 < p →
        0 < 1 + p * |lam| + p ^ 2 / 2 ∧
        (∀ y : ℝ, Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P) ∧
        (⨆ y : ℝ, ENNReal.ofReal
          (Real.exp (-((1 + p * |lam| + p ^ 2 / 2) * |y|))) *
            ∫⁻ ω, ‖initialProfile (S.B ω) lam y‖ₑ ^ p ∂P) ≤ 1 := by
  -- Convert the positive real moments to the extended nonnegative moments.
  have hb (p : ℝ) (hp : 0 < p) :
      0 < 1 + p * |lam| + p ^ 2 / 2 ∧
      (∀ y : ℝ, Integrable (fun ω => (initialProfile (S.B ω) lam y) ^ p) P) ∧
      (⨆ y : ℝ, ENNReal.ofReal
        (Real.exp (-((1 + p * |lam| + p ^ 2 / 2) * |y|))) *
          ∫⁻ ω, ‖initialProfile (S.B ω) lam y‖ₑ ^ p ∂P) ≤ 1 := by
    refine ⟨by positivity, fun y => (initialProfile_moment_provider P S lam p y hp).1, ?_⟩
    apply iSup_le
    intro y
    have hpow (ω : Ω) : ‖initialProfile (S.B ω) lam y‖ₑ ^ p =
        ENNReal.ofReal ((initialProfile (S.B ω) lam y) ^ p) := by
      change ‖Real.exp (S.B ω y + lam * y)‖ₑ ^ p =
        ENNReal.ofReal ((Real.exp (S.B ω y + lam * y)) ^ p)
      rw [Real.enorm_of_nonneg (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le]
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (initialProfile_moment_provider P S lam p y hp).1
      (Filter.Eventually.of_forall (fun ω => Real.rpow_nonneg (Real.exp_pos _).le p)),
      (initialProfile_moment_provider P S lam p y hp).2.1,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    apply Real.exp_le_one_iff.mpr
    have hl : lam * y ≤ |lam| * |y| := (le_abs_self _).trans_eq (abs_mul lam y)
    have hpl := mul_le_mul_of_nonneg_left hl hp.le
    nlinarith only [hpl, abs_nonneg y]
  refine ⟨?_, hb⟩
  intro p hp
  exact ⟨1 + p * |lam| + p ^ 2 / 2, (hb p hp).1,
    ((hb p hp).2.2).trans_lt ENNReal.one_lt_top⟩

/-- The initial-profile filtration of [BI-2.2] is compatible with the
forcing from `s`. Initial measurability and compatibility are conclusions,
obtained from the standing independence of `B` and the entire forcing. -/
theorem initialFiltration_isNoiseCompatible_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam s : ℝ) :
    Measurable (fun ω => initialProfile (S.B ω) lam) ∧
      Measurable[initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s s le_rfl]
        (fun ω => initialProfile (S.B ω) lam) ∧
      GreensCDRP.IsNoiseCompatible P S.W s
        (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) := by
  -- The exponential profile is a continuous map of the Brownian path.
  have hc : Continuous (fun B : C(ℝ, ℝ) => initialProfile B lam) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(ℝ, ℝ) × ℝ => Real.exp (p.1 p.2 + lam * p.2))
    exact (continuous_eval.add (continuous_const.mul continuous_snd)).rexp
  have hm : Measurable (fun ω => initialProfile (S.B ω) lam) :=
    hc.measurable.comp (aemeasurable_iff_measurable.mp
      S.brownian.aemeasurable_and_zero_provider.1)
  refine ⟨hm, ?_, ?_⟩
  · -- At the initial time the sigma-algebra contains the datum by construction.
    unfold initialFiltration
    rw [dite_eq_right (lt_irrefl s)]
    exact (comap_measurable _).mono le_sup_left le_rfl
  · -- Independence of the entire forcing passes to its completed future band.
    apply GreensCDRP.isNoiseCompatible_comap_sup_noiseSigma P S.W S.white_noise
      (fun ω => initialProfile (S.B ω) lam) hm s
    have hi : IndepFun (fun ω => initialProfile (S.B ω) lam) (fun ω h => S.W h ω) P :=
      S.independent.comp hc.measurable measurable_id
    apply indep_of_indep_of_le_right
      (GreensCDRP.indep_sup_nullSigmaAlgebra_right P hi)
    unfold GreensCDRP.noiseSigma
    refine sup_le_sup ?_ le_rfl
    apply iSup₂_le
    intro f _
    exact ((measurable_pi_apply f).comp (comap_measurable (fun ω h => S.W h ω))).comap_le

/-- The BG construction for [BI-2.2], retaining closed-time continuity,
positivity and strict-time finiteness on one event for the fixed datum. -/
private theorem exists_brownian_superposition_bg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.InitialHeatIntegrable s (initialProfile (S.B ω) lam)) ∧
    ∃ V : ℝ → ℝ → Ω → ℝ,
      GreensCDRP.IsSuperpositionProcess Z 1 s (fun ω => initialProfile (S.B ω) lam) V ∧
      (∀ (x : ℝ) (ω : Ω), V s x ω = initialProfile (S.B ω) lam x) ∧
      GreensCDRP.IsMildSolution P S.W s
        (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
        (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
          initialProfile (S.B ω) lam y) V ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) V ω ∧
        (∀ (t : ℝ), s ≤ t → ∀ x : ℝ, 0 < V t x ω) ∧
        GreensCDRP.SuperpositionFinite (Z ω) 1 s (initialProfile (S.B ω) lam)) ∧
      ∀ U : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P S.W s
          (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
          (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
            initialProfile (S.B ω) lam y) U →
        (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) U ω) →
        GreensCDRP.IsIndistinguishableOn P (Set.Ici s) U V := by
  classical
  let X₀ := fun ω => initialProfile (S.B ω) lam
  let V : ℝ → ℝ → Ω → ℝ := fun t x ω =>
    if h : s < t then (GreensCDRP.superposition (Z ω) 1 s t x h
      (GreensCDRP.initialDensityMeasure (X₀ ω))).toReal else X₀ ω x
  have hV : GreensCDRP.IsSuperpositionProcess Z 1 s X₀ V := by
    intro t hst x ω
    exact dite_eq_left hst
  have hVs (x : ℝ) (ω : Ω) : V s x ω = X₀ ω x := dite_eq_right (lt_irrefl s)
  have hadm := initialProfile_ae_admissible_provider P S lam
  have hpos : ∀ᵐ ω ∂P, ∀ y, 0 ≤ X₀ ω y :=
    Filter.Eventually.of_forall (fun ω y => (Real.exp_pos _).le)
  have hicm : ∀ᵐ ω ∂P, GreensCDRP.initialDensityMeasure (X₀ ω) ∈ GreensCDRP.icm :=
    hadm.mono (fun _ h => h.2.2.2.1)
  have hfilt := initialFiltration_isNoiseCompatible_provider P S lam s
  -- BG supplies the initial endpoint, joint continuity, common finiteness and uniqueness.
  obtain ⟨hheat, _, hall⟩ :=
    GreensCDRP.Provider.superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments
      Ω P S.W S.white_noise Z hZ s 1 (initialFiltration P S.W X₀ s) hfilt.2.2
      X₀ hfilt.2.1 hpos hicm
      (initialProfile_hasExponentiallyBoundedInitialMoments_provider P S lam).1
  obtain ⟨hmild, hcont, huniq⟩ := hall V hV hVs
  refine ⟨hheat, V, hV, hVs, hmild, ?_, ?_⟩
  · -- Finiteness converts the positive integral to the prescribed real process.
    filter_upwards [hcont, GreensCDRP.isRnField_ae_positive Ω P S.W S.white_noise Z hZ]
      with ω hc hz
    refine ⟨hc.2.2, ?_, hc.2.1⟩
    intro t ht x
    rcases eq_or_lt_of_le ht with heq | hst
    · rw [← heq, hVs]
      exact Real.exp_pos _
    · obtain ⟨_, hp, he⟩ := green_density_integrable_of_finite (Z ω) (X₀ ω) 1 s t x hst
        (fun y => Real.exp_pos _) (fun y => hz s y t x 1 hst.le) (hc.2.1 t hst x)
      rw [hV t hst x ω, ← he, ENNReal.toReal_ofReal hp.le]
      exact hp
  · intro U hU hUc
    exact (huniq U hU).2.2 hUc

/-- At unit temperature the prescribed Brownian-data superposition is
the mild SHE solution continuous through `s`; [BI-2.2]. The initial heat
integrability is explicit. A competing closed-time continuous mild solution
agrees on one event for all times and spatial points. -/
theorem exists_brownian_superposition_mild_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.InitialHeatIntegrable s (initialProfile (S.B ω) lam)) ∧
    ∃ V : ℝ → ℝ → Ω → ℝ,
      GreensCDRP.IsSuperpositionProcess Z 1 s (fun ω => initialProfile (S.B ω) lam) V ∧
      (∀ (x : ℝ) (ω : Ω), V s x ω = initialProfile (S.B ω) lam x) ∧
      GreensCDRP.IsMildSolution P S.W s
        (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
        (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
          initialProfile (S.B ω) lam y) V ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) V ω ∧
        ∀ (t : ℝ), s ≤ t → ∀ x : ℝ, 0 < V t x ω) ∧
      ∀ U : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P S.W s
          (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
          (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
            initialProfile (S.B ω) lam y) U →
        (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) U ω) →
        GreensCDRP.IsIndistinguishableOn P (Set.Ici s) U V := by
  obtain ⟨hheat, V, hV, hVs, hmild, hc, huniq⟩ :=
    exists_brownian_superposition_bg P S Z hZ lam s
  -- Keep the closed-time mild solution and its uniqueness conclusion.
  exact ⟨hheat, V, hV, hVs, hmild, hc.mono (fun _ h => ⟨h.1, h.2.1⟩), huniq⟩

/-- For the continuous chaos Green field of [BI-2.1], the Brownian-data
superposition in [BI-2.2] is integrable, strictly positive and continuous.
One event serves every strict terminal time and every spatial point for
the fixed initial datum. The real integral is identified with the existing
nonnegative extended superposition only on that event. -/
theorem brownian_superposition_ae_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t),
      (∀ x : ℝ,
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y) (volume : Measure ℝ) ∧
        0 < ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y ∧
        GreensCDRP.superposition (Z ω) 1 s t x hst
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) < ⊤ ∧
        ENNReal.ofReal (∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y) =
          GreensCDRP.superposition (Z ω) 1 s t x hst
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam))) ∧
      Continuous (fun x => ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
        initialProfile (S.B ω) lam y) := by
  obtain ⟨_, V, hV, _, _, hc, _⟩ := exists_brownian_superposition_bg P S Z hZ lam s
  -- Use BG finiteness and continuity on the same all-time, all-space event.
  filter_upwards [hc,
    GreensCDRP.isRnField_ae_positive Ω P S.W S.white_noise Z hZ] with ω hc hz
  intro t hst
  have hi (x : ℝ) := green_density_integrable_of_finite (Z ω)
    (initialProfile (S.B ω) lam) 1 s t x hst
    (fun y => Real.exp_pos _) (fun y => hz s y t x 1 hst.le) (hc.2.2 t hst x)
  have he (x : ℝ) :
      (∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst * initialProfile (S.B ω) lam y) =
        V t x ω := by
    rw [hV t hst x ω, ← (hi x).2.2, ENNReal.toReal_ofReal (hi x).2.1.le]
  refine ⟨fun x => ⟨(hi x).1, (hi x).2.1, hc.2.2 t hst x, (hi x).2.2⟩, ?_⟩
  -- Restrict joint closed-time continuity to the terminal spatial slice.
  have hslice : Continuous (fun x => V t x ω) :=
    hc.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hst.le, Set.mem_univ x⟩)
  exact hslice.congr (fun x => (he x).symm)

/-- The superposition in [BI-2.2] has a measurable continuous-path version
on the closed time domain. The constant profile `1` is an allowed null-set
modification: the full initial and integral characterization is a.e., and
no equality is claimed on exceptional samples. -/
theorem exists_brownian_superposition_continuous_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    ∃ U : Ω → C(Set.Ici s × ℝ, ℝ), Measurable U ∧
      ∀ᵐ ω ∂P,
        (∀ x : ℝ, U ω (⟨s, le_rfl⟩, x) = initialProfile (S.B ω) lam x) ∧
        (∀ q : Set.Ici s × ℝ, 0 < U ω q) ∧
        ∀ (t : ℝ) (hst : s < t) (x : ℝ),
          Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
            initialProfile (S.B ω) lam y) (volume : Measure ℝ) ∧
          U ω (⟨t, hst.le⟩, x) =
            ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
              initialProfile (S.B ω) lam y := by
  classical
  obtain ⟨_, V, hV, hVs, hmild, hc, _⟩ :=
    exists_brownian_superposition_bg P S Z hZ lam s
  -- Choose a measurable probability-one continuity event for the whole closed domain.
  obtain ⟨E, hEae, hEm, hEc⟩ := hc.exists_measurable_mem
  have hpath (ω : Ω) (hω : ω ∈ E) :
      Continuous (fun q : Set.Ici s × ℝ => V q.1 q.2 ω) :=
    (hEc ω hω).1.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun q => ⟨q.1.2, Set.mem_univ q.2⟩)
  let U : Ω → C(Set.Ici s × ℝ, ℝ) := fun ω =>
    if hω : ω ∈ E then ⟨fun q => V q.1 q.2 ω, hpath ω hω⟩
    else ContinuousMap.const _ 1
  let : LocallyCompactSpace (Set.Ici s) := isClosed_Ici.locallyCompactSpace
  have hUm : Measurable U := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    have hVm : Measurable (V q.1 q.2) := by
      by_cases hst : s < (q.1 : ℝ)
      · exact hmild.1.comp (measurable_id.prodMk
          (measurable_const (a := ((⟨q.1, hst⟩, q.2) : Set.Ioi s × ℝ))))
      · have heq : (q.1 : ℝ) = s := le_antisymm (not_lt.mp hst) q.1.2
        have he : V q.1 q.2 = fun ω => initialProfile (S.B ω) lam q.2 := by
          funext ω
          rw [heq, hVs]
        rw [he]
        exact (ContinuousMap.measurable_eval q.2).comp
          (initialFiltration_isNoiseCompatible_provider P S lam s).1
    -- Use the constant profile only off the common event.
    have heq : (fun ω => U ω q) = E.piecewise (V q.1 q.2) (fun _ => (1 : ℝ)) := by
      funext ω
      dsimp [U, Set.piecewise]
      split_ifs <;> rfl
    rw [heq]
    exact hVm.piecewise hEm measurable_const
  refine ⟨U, hUm, ?_⟩
  filter_upwards [hEae,
    GreensCDRP.isRnField_ae_positive Ω P S.W S.white_noise Z hZ] with ω hω hz
  have he (q : Set.Ici s × ℝ) : U ω q = V q.1 q.2 ω := by
    dsimp [U]
    rw [dite_eq_left hω]
    rfl
  refine ⟨fun x => (he (⟨s, le_rfl⟩, x)).trans (hVs x ω),
    fun q => (he q).symm ▸ (hEc ω hω).2.1 q.1 q.1.2 q.2, ?_⟩
  intro t hst x
  -- Convert the finite positive superposition for this same process to its real integral.
  have hint := green_density_integrable_of_finite (Z ω)
    (initialProfile (S.B ω) lam) 1 s t x hst
    (fun y => Real.exp_pos _) (fun y => hz s y t x 1 hst.le)
    ((hEc ω hω).2.2 t hst x)
  refine ⟨hint.1, ?_⟩
  rw [he, hV t hst x ω, ← hint.2.2, ENNReal.toReal_ofReal hint.2.1.le]

end KPZInvariance
