module
public import KPZInvariance.Frozen.BI.K14cGreenIdentification.GreenChaosKernel
public import KPZInvariance.Frozen.BI.K14cGreenIdentification.GreenChaosNormFactor

public import KPZInvariance.Chaos.MollifiedExpansion
public import KPZInvariance.Chaos.KernelBounds
public import GaussianAnalysis.Isonormal.JointRepresentative
public import GreensCDRP.WalshChaos.ChaosIsometry
public import GreensCDRP.WalshChaos.RhoKNorm
public import GreensCDRP.Analysis.MomentKernelNorm
public import GreensCDRP.Analysis.RhoKCoefficientSeries
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩




private theorem greenChaosNormFactor_eq (T : {a : ℝ // 0 < a}) (n : ℕ) :
    greenChaosNormFactor T n = Real.sqrt (GreensCDRP.rhoKNormCoefficient n) *
      (T : ℝ) ^ ((n : ℝ) / 4) := by
  rw [greenChaosNormFactor, GreensCDRP.rhoKNormCoefficient,
    Real.sqrt_mul (GreensCDRP.rhoK_norm_coefficient_pos n).le]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul T.property.le]
  congr 1
  ring

private theorem greenChaosKernel_coe (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x y : ℝ) :
    (greenChaosKernel n s T x y : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
      GreensCDRP.rhoK n s y (s + T) x := by
  have hh : GreensCDRP.heat (s + T - s) (x - y) ≠ 0 :=
    (GreensCDRP.HeatKernel.heat_pos (by simpa only [add_sub_cancel_left] using T.property) _).ne'
  unfold greenChaosKernel
  filter_upwards [Lp.coeFn_smul (GreensCDRP.heat (s + T - s) (x - y))
    ((GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq n s y (s + T) x
      (lt_add_of_pos_right s T.property)).1.toLp _),
    (GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq n s y (s + T) x
      (lt_add_of_pos_right s T.property)).1.coeFn_toLp] with q hq hr
  simp only [hq, Pi.smul_apply, hr, smul_eq_mul]
  exact mul_div_cancel₀ _ hh

private theorem greenChaosKernel_norm (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x y : ℝ) :
    ‖greenChaosKernel n s T x y‖ =
      GreensCDRP.heat T (x - y) * greenChaosNormFactor T n := by
  unfold greenChaosKernel
  rw [norm_smul, Real.norm_of_nonneg (GreensCDRP.HeatKernel.heat_nonneg _ _),
    GreensCDRP.norm_toLp_normalized_rhoK n s y (s + T) x
      (lt_add_of_pos_right s T.property), add_sub_cancel_left, greenChaosNormFactor_eq]
  rw [GreensCDRP.rhoKNormCoefficient]

/-- The unnormalized `ρ_n` class has precisely the point-to-point norm
used in [BI-6.1]. Chronology removes the symmetric-kernel factorial.
Order zero is the deterministic heat term, also covered by the norm formula. -/
theorem greenChaosKernel_spec_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    (∀ (n : ℕ) (y : ℝ),
      (greenChaosKernel n s T x y : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GreensCDRP.rhoK n s y (s + T) x ∧
      ‖I n (greenChaosKernel n s T x y)‖ =
        GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) ∧
    (∀ y : ℝ, (I 0 (greenChaosKernel 0 s T x y) : Ω → ℝ) =ᵐ[P]
      fun _ => GreensCDRP.heat T (x - y)) := by
  constructor
  · intro n y
    have hrep := greenChaosKernel_coe n s T x y
    refine ⟨hrep, ?_⟩
    have hc : ∀ᵐ q ∂(volume : Measure (Fin n → ℝ × ℝ)),
        ¬ StrictMono (fun i => (q i).1) → greenChaosKernel n s T x y q = 0 := by
      filter_upwards [hrep] with q hq hn
      rw [hq]
      exact le_antisymm (le_of_not_gt (fun hp =>
        hn ((GreensCDRP.rhoK_pos_iff n s y (s + T) x q).mp hp).2.1))
        (GreensCDRP.rhoK_nonneg n s y (s + T) x q)
    have hiso := GreensCDRP.inner_multipleWienerIntegral_of_strictMono P W hW I hI n
      (greenChaosKernel n s T x y) (greenChaosKernel n s T x y) hc hc
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hiso
    have hn := greenChaosKernel_norm n s T x y
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg
      (GreensCDRP.HeatKernel.heat_nonneg _ _) (Real.sqrt_nonneg _))).mp
        (hiso.trans (congrArg (fun a : ℝ => a ^ 2) hn))
  · intro y
    obtain ⟨one, hone, hzero⟩ :=
      GreensCDRP.exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
    have hr : (greenChaosKernel 0 s T x y : (Fin 0 → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun _ => GreensCDRP.heat T (x - y) := by
      filter_upwards [greenChaosKernel_coe 0 s T x y] with q hq
      rw [hq]
      simp [GreensCDRP.rhoK, Fin.snoc]
    rw [hzero _ _ hr]
    filter_upwards [Lp.coeFn_smul (GreensCDRP.heat T (x - y)) one, hone] with ω hω ho
    simp only [hω, Pi.smul_apply, ho, smul_eq_mul, mul_one]

/-- The point-to-point factors, and their Brownian-initial endpoint
majorants, are summable in [BI-6.1]. Every majorant is integrable over the
initial endpoint. The parity-wise ratio test includes order zero. -/
theorem greenChaosNormFactor_summable_provider (T : {a : ℝ // 0 < a}) (x : ℝ) :
    greenChaosNormFactor T 0 = 1 ∧
    (∀ n, 0 < greenChaosNormFactor T n) ∧
    Summable (greenChaosNormFactor T) ∧
    (∀ n, Integrable (fun y : ℝ =>
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n)) ∧
    Summable (fun n => ∫ y : ℝ,
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) := by
  -- The accepted coefficient series implements the ratio test in each parity.
  have hsum : Summable (greenChaosNormFactor T) := by
    have h := GreensCDRP.summable_sqrt_rhoK_norm_coefficient 0
      ((T : ℝ) ^ (1 / 4 : ℝ))
    simp only [pow_zero, one_mul] at h
    convert h using 1
    ext n
    rw [greenChaosNormFactor_eq, ← Real.rpow_mul_natCast T.property.le]
    congr 2
    ring
  -- Gaussian decay absorbs the Brownian endpoint weight.
  have hi : Integrable (fun y : ℝ => Real.exp |y| * GreensCDRP.heat T (x - y)) := by
    have hdom := (heat_integral_exp T x 1 T.property).1.add
      (heat_integral_exp T x (-1) T.property).1
    apply hdom.mono' ?_ ?_
    · exact (Real.continuous_exp.comp continuous_abs).measurable.aestronglyMeasurable.mul
        ((GreensCDRP.measurable_heat.comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable)
    · filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (GreensCDRP.HeatKernel.heat_nonneg _ _))]
      have he : Real.exp |y| ≤ Real.exp (1 * y) + Real.exp (-1 * y) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy, one_mul]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos hy, neg_one_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      change Real.exp |y| * GreensCDRP.heat T (x - y) ≤
        GreensCDRP.heat T (x - y) * Real.exp (1 * y) +
          GreensCDRP.heat T (x - y) * Real.exp (-1 * y)
      calc
        _ ≤ (Real.exp (1 * y) + Real.exp (-1 * y)) *
          GreensCDRP.heat T (x - y) := mul_le_mul_of_nonneg_right he
            (GreensCDRP.HeatKernel.heat_nonneg _ _)
        _ = _ := by ring
  refine ⟨?_, ?_, hsum, fun n => hi.mul_const _, ?_⟩
  · rw [greenChaosNormFactor]
    have hz : GreensCDRP.rhoKNormCoefficient 0 = 1 := by
      unfold GreensCDRP.rhoKNormCoefficient
      exact GreensCDRP.rhoK_norm_coefficient_zero
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, hz, Real.sqrt_one]
  · intro n
    exact Real.sqrt_pos.mpr (mul_pos (GreensCDRP.rhoK_norm_coefficient_pos n)
      (Real.rpow_pos_of_pos T.property _))
  · simpa only [integral_mul_const] using hsum.mul_left
      (∫ y : ℝ, Real.exp |y| * GreensCDRP.heat T (x - y))

/-- Endpoint measurability of the deterministic Green kernel in [BI-6.1]. -/
theorem stronglyMeasurable_greenChaosKernel (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x : ℝ) :
    StronglyMeasurable (greenChaosKernel n s T x) := by
  have hm (y : ℝ) : MemLp (GreensCDRP.rhoK n s y (s + T) x) 2 volume :=
    (Lp.memLp (greenChaosKernel n s T x y)).ae_eq (greenChaosKernel_coe n s T x y)
  have he : greenChaosKernel n s T x = fun y => (hm y).toLp
      (GreensCDRP.rhoK n s y (s + T) x) := by
    funext y
    exact Lp.ext ((greenChaosKernel_coe n s T x y).trans (hm y).coeFn_toLp.symm)
  rw [he]
  exact GreensCDRP.stronglyMeasurable_toLp_fibers volume _
    (measurable_rhoK_comp n measurable_const measurable_fst measurable_const
      measurable_const measurable_snd) hm

/-- Joint forcing-measurable versions of the Green coefficients in [BI-6.1].
The A3 API `GaussianAnalysis.exists_joint_l2_representative` constructs a global
joint representative on the trimmed forcing sigma-algebra. This replaces the
source's local product-L² construction and countable patching, packaged in
general form by A3. Afterwards, `GaussianAnalysis.eLpNorm_joint_l2_representative`
transfers bounded-interval L² bounds to the joint representative.
Planned deviation BI-DEV-1 (campaigns/brownian-invariance/DEVIATIONS.md). -/
theorem exists_greenChaos_representatives {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ A : ℕ → ℝ × Ω → ℝ,
      (∀ n, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (fun ω h => W h ω) inferInstance)] (A n)) ∧
      (∀ n y, (fun ω => A n (y, ω)) =ᵐ[P]
        (I n (greenChaosKernel n s T x y) : Ω → ℝ)) ∧
      (∀ (n : ℕ) (m : ℤ), MemLp (A n) 2
        ((volume.restrict (Ico (m : ℝ) (m + 1))).prod P)) ∧
      (∀ y ω, A 0 (y, ω) = GreensCDRP.heat T (x - y)) := by
  classical
  let m := MeasurableSpace.comap (fun ω h => W h ω) inferInstance
  let : MeasurableSpace Ω := m₀
  have hm : m ≤ m₀ := (measurable_pi_iff.mpr hW.1).comap_le
  let N (n : ℕ) := (I n).codRestrict (lpMeas ℝ ℝ m 2 P)
    (fun g => multipleIntegral_aestronglyMeasurable_noise P W hW n (I n) (hI n) g)
  let E := lpMeasToLpTrimLie ℝ ℝ 2 P hm
  have hs (n : ℕ) : StronglyMeasurable
      (fun y => E (N n (greenChaosKernel n s T x y))) :=
    E.continuous.comp_stronglyMeasurable
      ((N n).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_greenChaosKernel n s T x))
  -- A3 supplies the global joint version in place of local construction and patching.
  choose R hRm hR using fun n => @GaussianAnalysis.exists_joint_l2_representative
    ℝ Ω ℝ inferInstance m _ _ _ (P.trim hm) _ (hs n)
  have hrep (n : ℕ) (y : ℝ) : (fun ω => R n (y, ω)) =ᵐ[P]
      (I n (greenChaosKernel n s T x y) : Ω → ℝ) :=
    (ae_eq_of_ae_eq_trim (hR n y)).trans
      (lpMeasToLpTrim_ae_eq hm (N n (greenChaosKernel n s T x y)))
  let A (n : ℕ) : ℝ × Ω → ℝ := if n = 0 then
    fun p => GreensCDRP.heat T (x - p.1) else R n
  have hAm (n : ℕ) : Measurable[MeasurableSpace.prod inferInstance m] (A n) := by
    by_cases hn : n = 0
    · simp only [A, ite_eq_left hn]
      exact GreensCDRP.measurable_heat.comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))
    · simp only [A, ite_eq_right hn]
      exact (hRm n).measurable
  have hAr (n : ℕ) (y : ℝ) : (fun ω => A n (y, ω)) =ᵐ[P]
      (I n (greenChaosKernel n s T x y) : Ω → ℝ) := by
    by_cases hn : n = 0
    · subst n
      exact (greenChaosKernel_spec_provider P W hW I hI s T x).2 y |>.symm
    · simpa only [A, ite_eq_right hn] using hrep n y
  refine ⟨A, hAm, hAr, ?_, fun _ _ => by simp only [A, ite_eq_left rfl]⟩
  intro n j
  let μ := volume.restrict (Ico (j : ℝ) (j + 1))
  have hsm : StronglyMeasurable (fun y => I n (greenChaosKernel n s T x y)) :=
    (I n).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_greenChaosKernel n s T x)
  have hbounded : MemLp (fun y => I n (greenChaosKernel n s T x y)) 2 μ := by
    apply MemLp.of_bound hsm.aestronglyMeasurable
      ((Real.sqrt (2 * Real.pi * T))⁻¹ * greenChaosNormFactor T n)
    filter_upwards [] with y
    rw [((greenChaosKernel_spec_provider P W hW I hI s T x).1 n y).2]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [GreensCDRP.HeatKernel.heat_eq_of_pos T.property]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (mul_nonneg (by norm_num) T.property.le)))
  have hstrong : StronglyMeasurable (A n) :=
    ((hAm n).comp (measurable_fst.prodMk (measurable_snd.mono le_rfl hm))).stronglyMeasurable
  -- A3's product-norm identity verifies local L² membership of the chosen version.
  have he := GaussianAnalysis.eLpNorm_joint_l2_representative μ P _
    hsm.aestronglyMeasurable (A n) hstrong (ae_of_all _ (hAr n))
  change eLpNorm (A n) 2 (μ.prod P) < ∞
  rw [he]
  exact hbounded.eLpNorm_lt_top

/-- The Brownian exponential as a continuous initial-measurable L² family;
its exact norm is the endpoint weight of [BI-6.1]. -/
theorem exists_initialProfile_L2_family {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P) :
    ∃ a : ℝ → lpMeas ℝ ℝ (MeasurableSpace.comap S.B inferInstance) 2 P,
      Continuous a ∧
      (∀ y, ((a y).1 : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y) ∧
      (∀ y, ‖a y‖ = Real.exp |y|) := by
  obtain ⟨ζ, hζ, _⟩ := GaussianAnalysis.exists_brownian_interval_linearIsometry_provider
    P S.B S.brownian.1 S.brownian.2.1 S.brownian.2.2
  let W := fun h => (ζ h : Ω → ℝ)
  have hW : GaussianAnalysis.IsIsonormalProcess P W := hζ.2.2.1
  let E := fun y => gaussianExpL2 P W hW (GaussianAnalysis.orientedIntervalTest y)
  have he (y : ℝ) : (E y : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y := by
    filter_upwards [gaussianExpL2_coe P W hW (GaussianAnalysis.orientedIntervalTest y),
      hζ.2.1 y] with ω h1 h2
    simpa only [initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero] using
      h1.trans (congrArg Real.exp h2)
  have hm (y : ℝ) : E y ∈ lpMeas ℝ ℝ (MeasurableSpace.comap S.B inferInstance) 2 P := by
    apply AEStronglyMeasurable.congr _ (he y).symm
    simp only [initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero]
    exact (((ContinuousMap.measurable_eval y).comp
      (show Measurable[MeasurableSpace.comap S.B inferInstance] S.B from
        measurable_iff_comap_le.mpr le_rfl)).exp).aestronglyMeasurable
  refine ⟨fun y => ⟨E y, hm y⟩, ?_, he, ?_⟩
  · apply Continuous.subtype_mk
    exact (continuous_gaussianExpL2 P W hW).comp
      GaussianAnalysis.continuous_orientedIntervalTest
  · intro y
    change ‖E y‖ = _
    rw [gaussianExpL2_norm, (GaussianAnalysis.orientedIntervalTest_properties_provider y y).2.1]

private theorem stronglyMeasurable_scalarKernelTensor {A Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (g : A → E) (a : A → Lp ℝ 2 P)
    (hg : StronglyMeasurable g) (ha : StronglyMeasurable a) :
    StronglyMeasurable (fun y => scalarKernelTensor P (g y) (a y)) := by
  let M : E →L[ℝ] Lp ℝ 2 P →L[ℝ] Lp E 2 P := scalarKernelTensor P
  change StronglyMeasurable (fun y => M (g y) (a y))
  clear_value M
  exact M.continuous₂.comp_stronglyMeasurable (hg.prodMk ha)

/-- Tensoring an endpoint weight with its chronological Green kernel yields
the integrable random kernels used before Fubini in [BI-6.1]. -/
theorem exists_weighted_green_kernels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (J : (n : ℕ) → initialChronologicalKernelSpace P S.B n →L[ℝ] Lp ℝ 2 P)
    (hJ : IsInitialChaosAction P S.B I J)
    (hJn : ∀ n (F : initialChronologicalKernelSpace P S.B n), ‖J n F‖ = ‖F.1‖)
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ (F : (n : ℕ) → ℝ → initialChronologicalKernelSpace P S.B n)
      (U : ℕ → ℝ → Lp ℝ 2 P),
      (∀ n, StronglyMeasurable (F n)) ∧
      (∀ n y, ((F n y).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P]
        fun ω => initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y) ∧
      (∀ n y, U n y = J n (F n y)) ∧
      (∀ n, StronglyMeasurable (U n)) ∧
      (∀ n y, (U n y : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y *
        (I n (greenChaosKernel n s T x y) : Ω → ℝ) ω) ∧
      (∀ n y, ‖(F n y).1‖ = Real.exp |y| * GreensCDRP.heat T (x - y) *
        greenChaosNormFactor T n) ∧
      (∀ n y, ‖U n y‖ = Real.exp |y| * GreensCDRP.heat T (x - y) *
        greenChaosNormFactor T n) ∧
      (∀ n, Integrable (F n)) ∧ (∀ n, Integrable (U n)) := by
  classical
  obtain ⟨a, ha, har, han⟩ := exists_initialProfile_L2_family P S
  have hg (n : ℕ) (y : ℝ) : ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      ¬ StrictMono (fun i => (z i).1) → greenChaosKernel n s T x y z = 0 := by
    filter_upwards [greenChaosKernel_coe n s T x y] with z hz hn
    rw [hz]
    exact le_antisymm (le_of_not_gt (fun hp =>
      hn ((GreensCDRP.rhoK_pos_iff n s y (s + T) x z).mp hp).2.1))
      (GreensCDRP.rhoK_nonneg n s y (s + T) x z)
  let F (n : ℕ) (y : ℝ) : initialChronologicalKernelSpace P S.B n :=
    ⟨scalarKernelTensor P (greenChaosKernel n s T x y) (a y).1,
      scalarKernelTensor_mem_initialChronologicalKernelSpace P S.B n (a y)
        (greenChaosKernel n s T x y) (hg n y)⟩
  let U (n : ℕ) (y : ℝ) := J n (F n y)
  have hFm (n : ℕ) : StronglyMeasurable (F n) := by
    have ham : StronglyMeasurable (fun y => (a y).1) :=
      continuous_subtype_val.comp_stronglyMeasurable ha.stronglyMeasurable
    have ht := stronglyMeasurable_scalarKernelTensor P (greenChaosKernel n s T x)
      (fun y => (a y).1) (stronglyMeasurable_greenChaosKernel n s T x) ham
    exact (Embedding.comp_stronglyMeasurable_iff
      (g := (Subtype.val : initialChronologicalKernelSpace P S.B n →
        Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P))
      (f := F n) Topology.IsEmbedding.subtypeVal).mp ht
  have hUm (n : ℕ) : StronglyMeasurable (U n) :=
    (J n).continuous.comp_stronglyMeasurable (hFm n)
  have hFr (n : ℕ) (y : ℝ) : ((F n y).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
      =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y := by
    filter_upwards [scalarKernelTensor_coe P (greenChaosKernel n s T x y) (a y).1,
      har y] with ω h1 h2
    exact h1.trans (congrArg (fun c => c • greenChaosKernel n s T x y) h2)
  have hUr (n : ℕ) (y : ℝ) : (U n y : Ω → ℝ) =ᵐ[P] fun ω =>
      initialProfile (S.B ω) 0 y * (I n (greenChaosKernel n s T x y) : Ω → ℝ) ω := by
    filter_upwards [hJ n (a y) (greenChaosKernel n s T x y) (hg n y) (F n y)
      (scalarKernelTensor_coe P (greenChaosKernel n s T x y) (a y).1), har y] with ω h1 h2
    exact h1.trans (congrArg (fun c => c * (I n (greenChaosKernel n s T x y) : Ω → ℝ) ω) h2)
  have hFn (n : ℕ) (y : ℝ) : ‖(F n y).1‖ =
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n := by
    change ‖scalarKernelTensor P (greenChaosKernel n s T x y) (a y).1‖ = _
    rw [scalarKernelTensor_norm, greenChaosKernel_norm]
    change ‖a y‖ * _ = _
    rw [han, mul_assoc]
  have hUn (n : ℕ) (y : ℝ) : ‖U n y‖ =
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n :=
    (hJn n (F n y)).trans (hFn n y)
  have hFi (n : ℕ) : Integrable (F n) :=
    ((greenChaosNormFactor_summable_provider T x).2.2.2.1 n).mono'
      (hFm n).aestronglyMeasurable (ae_of_all _ (fun y => (hFn n y).le))
  exact ⟨F, U, hFm, hFr, fun _ _ => rfl, hUm, hUr, hFn, hUn, hFi,
    fun n => (J n).integrable_comp (hFi n)⟩

end KPZInvariance

end
