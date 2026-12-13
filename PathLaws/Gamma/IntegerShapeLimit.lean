module

public import PathLaws.Frozen.KH.GammaIntegerShapeLimit.IntegerShapeCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Stirling
import PathLaws.Probability.ScalarLawsAux
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Integer-shape Gamma limits for H `gammaexp`, with the CLT route of KH-E44. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace PathLaws.Gamma

private lemma density_nat (a : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    gammaPDFReal ((a : ℝ) + 1) 1 x = x ^ a * Real.exp (-x) / a.factorial := by
  rw [gammaPDFReal, ite_eq_left hx, Real.one_rpow, Real.Gamma_nat_eq_factorial,
    add_sub_cancel_right, Real.rpow_natCast, one_mul]
  ring

private lemma density_conv (a : ℕ) (x : ℝ) :
    (∫⁻ u : ℝ, gammaPDF ((a : ℝ) + 1) 1 u * gammaPDF 1 1 (-u + x)) =
      gammaPDF ((a : ℝ) + 1 + 1) 1 x := by
  by_cases hx : 0 ≤ x
  · have hs : ∀ u : ℝ, gammaPDF ((a : ℝ) + 1) 1 u * gammaPDF 1 1 (-u + x) =
        (Icc 0 x).indicator
          (fun u : ℝ => ENNReal.ofReal (u ^ a * Real.exp (-x) / a.factorial)) u := by
      intro u
      by_cases hu : u ∈ Icc 0 x
      · have hd0 : gammaPDFReal 1 1 (-u + x) = Real.exp (-(-u + x)) := by
          simpa only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
            pow_zero, one_mul, div_one] using density_nat 0 (-u + x) (by linarith [hu.2])
        rw [indicator_of_mem hu, gammaPDF, gammaPDF, density_nat a u hu.1, hd0,
          ← ENNReal.ofReal_mul (div_nonneg
            (mul_nonneg (pow_nonneg hu.1 _) (Real.exp_pos _).le) (Nat.cast_nonneg _))]
        congr 1
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
          show -u + -(-u + x) = -x by ring]
      · rw [indicator_of_notMem hu]
        by_cases hu0 : u < 0
        · rw [gammaPDF_of_neg hu0, zero_mul]
        · have hux : x < u := by
            simp only [mem_Icc, not_and_or, not_le] at hu
            exact hu.resolve_left hu0
          rw [gammaPDF_of_neg (by linarith : -u + x < 0), mul_zero]
    simp_rw [hs]
    rw [lintegral_indicator measurableSet_Icc]
    have hi : IntegrableOn (fun u : ℝ => u ^ a * Real.exp (-x) / a.factorial) (Icc 0 x) :=
      (by fun_prop : Continuous (fun u : ℝ => u ^ a * Real.exp (-x) / a.factorial)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Icc (fun u hu =>
        div_nonneg (mul_nonneg (pow_nonneg hu.1 _) (Real.exp_pos _).le) (Nat.cast_nonneg _))),
      integral_div, integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx, integral_pow]
    rw [gammaPDF, show (a : ℝ) + 1 + 1 = ((a + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      density_nat (a + 1) x hx, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, zero_pow (Nat.succ_ne_zero a), sub_zero]
    congr 1
    field_simp
  · rw [gammaPDF_of_neg (lt_of_not_ge hx)]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ fun u => by
      change gammaPDF ((a : ℝ) + 1) 1 u * gammaPDF 1 1 (-u + x) = 0
      by_cases hu : u < 0
      · rw [gammaPDF_of_neg hu, zero_mul]
      · rw [gammaPDF_of_neg (by linarith : -u + x < 0), mul_zero]

/-- H `gammaexp`, KH-E44: convolution with a unit exponential increases an
integer Gamma shape by one. -/
private theorem gammaMeasure_nat_conv_exp (a : ℕ) :
    gammaMeasure ((a : ℝ) + 1) 1 ∗ expMeasure 1 =
      gammaMeasure ((a : ℝ) + 1 + 1) 1 := by
  -- Convolve the two densities; their exponential factors combine.
  have hm (s : ℝ) : Measurable (gammaPDF s 1) :=
    (measurable_gammaPDFReal s 1).ennreal_ofReal
  rw [expMeasure, gammaMeasure, gammaMeasure, gammaMeasure,
    conv_withDensity_eq_lconvolution (hm _) (hm _)]
  congr 1
  funext x
  exact density_conv a x

private lemma integral_density_nat (a : ℕ) :
    Integrable (gammaPDFReal ((a : ℝ) + 1) 1) ∧
      (∫ x : ℝ, gammaPDFReal ((a : ℝ) + 1) 1 x) = 1 := by
  refine ⟨PathLaws.integrable_gammaPDFReal _ _ (by positivity) zero_lt_one, ?_⟩
  have hn : ∀ x, (gammaPDF ((a : ℝ) + 1) 1 x).toReal =
      gammaPDFReal ((a : ℝ) + 1) 1 x := fun x =>
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by positivity) zero_lt_one x)
  have hm : Measurable (gammaPDF ((a : ℝ) + 1) 1) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [← integral_congr_ae (ae_of_all _ hn),
    integral_toReal hm.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    lintegral_gammaPDF_eq_one (by positivity) zero_lt_one, ENNReal.toReal_one]

private lemma unit_exp_moment (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (expMeasure 1) ∧
      (∫ x : ℝ, x ^ k ∂expMeasure 1) = k.factorial := by
  -- Multiplication by the monomial gives a higher integer Gamma density.
  have hd (x : ℝ) : (gammaPDF 1 1 x).toReal * x ^ k =
      (k.factorial : ℝ) * gammaPDFReal ((k : ℝ) + 1) 1 x := by
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]
    by_cases hx : 0 ≤ x
    · have h0 : gammaPDFReal 1 1 x = Real.exp (-x) := by
        simpa only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
          pow_zero, one_mul, div_one] using density_nat 0 x hx
      rw [h0, density_nat k x hx]
      field_simp
    · simp only [gammaPDFReal, ite_eq_right hx, zero_mul, mul_zero]
  have hi := (PathLaws.integrable_gammaPDFReal ((k : ℝ) + 1) 1
    (by positivity) zero_lt_one).const_mul (k.factorial : ℝ)
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  constructor
  · rw [expMeasure, gammaMeasure]
    exact (integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
        (by simpa only [smul_eq_mul, hd] using hi)
  · rw [expMeasure, gammaMeasure,
      integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, hd, integral_const_mul, (integral_density_nat k).2, mul_one]

private lemma sum_exp_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, HasLaw (X i) (expMeasure 1) P)
    (hindep : iIndepFun X P) (a : ℕ) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (a + 1), X i ω)
      (gammaMeasure ((a : ℝ) + 1) 1) P := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction a with
  | zero => simpa only [Finset.sum_range_one, Nat.cast_zero, zero_add, expMeasure] using hX 0
  | succ a ih =>
    let : IsProbabilityMeasure (gammaMeasure ((a : ℝ) + 1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    have hi := hindep.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).aemeasurable)
      (Finset.notMem_range_self (n := a + 1))
    have hsum : (∑ i ∈ Finset.range (a + 1), X i) =
        (fun ω => ∑ i ∈ Finset.range (a + 1), X i ω) := by
      funext ω
      exact Finset.sum_apply ω (Finset.range (a + 1)) X
    rw [hsum] at hi
    have hh := IndepFun.hasLaw_add ih (hX (a + 1)) hi
    rw [gammaMeasure_nat_conv_exp] at hh
    have hadd : (fun ω => ∑ i ∈ Finset.range (a + 1), X i ω) + X (a + 1) =
        (fun ω => ∑ i ∈ Finset.range (a + 1 + 1), X i ω) := by
      funext ω
      exact (Finset.sum_range_succ (fun i => X i ω) (a + 1)).symm
    rw [hadd] at hh
    simpa only [Nat.cast_add, Nat.cast_one] using hh

private lemma normal_cdf_continuous : Continuous (cdf (gaussianReal 0 1)) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.2
  intro x
  have hs := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf, measure_singleton] at hs
  apply (monotone_cdf (gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim.2
  rw [(cdf (gaussianReal 0 1)).rightLim_eq]
  apply le_antisymm ((monotone_cdf _).leftLim_le le_rfl)
  exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hs.symm)

private lemma monotone_joint_limit {ι : Type*} {p : Filter ι}
    (F : ι → ℝ → ℝ) (f : ℝ → ℝ) (hmono : ∀ i, Monotone (F i))
    (hf : Continuous f) (hpoint : ∀ x, Tendsto (fun i => F i x) p (𝓝 (f x))) (x : ℝ) :
    Tendsto (fun q : ι × ℝ => F q.1 q.2) (p ×ˢ 𝓝 x) (𝓝 (f x)) := by
  -- Monotonicity traps moving thresholds between two fixed thresholds.
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨a, b, hx, hab⟩ := ((hf.tendsto x).eventually_const_lt hl).exists_Ioo_subset
    let c := (a + x) / 2
    have hc : c < x := by dsimp [c]; linarith [hx.1]
    have hfc : l < f c := hab ⟨by dsimp [c]; linarith [hx.1], hc.trans hx.2⟩
    have hp := ((hpoint c).comp (tendsto_fst (g := 𝓝 x))).eventually_const_lt hfc
    have hq := (tendsto_snd (f := p) (g := 𝓝 x)).eventually_const_lt hc
    filter_upwards [hp, hq] with q h1 h2
    exact h1.trans_le (hmono q.1 h2.le)
  · intro u hu
    obtain ⟨a, b, hx, hab⟩ := ((hf.tendsto x).eventually_lt_const hu).exists_Ioo_subset
    let c := (x + b) / 2
    have hc : x < c := by dsimp [c]; linarith [hx.2]
    have hfc : f c < u := hab ⟨hx.1.trans hc, by dsimp [c]; linarith [hx.2]⟩
    have hp := ((hpoint c).comp (tendsto_fst (g := 𝓝 x))).eventually_lt_const hfc
    have hq := (tendsto_snd (f := p) (g := 𝓝 x)).eventually_lt_const hc
    filter_upwards [hp, hq] with q h1 h2
    exact (hmono q.1 h2.le).trans_lt h1

private lemma monotone_locally_uniform {ι : Type*} {p : Filter ι}
    (F : ι → ℝ → ℝ) (f : ℝ → ℝ) (hmono : ∀ i, Monotone (F i))
    (hf : Continuous f) (hpoint : ∀ x, Tendsto (fun i => F i x) p (𝓝 (f x))) :
    TendstoLocallyUniformly F f p := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.2
  intro x
  exact (((hf.tendsto x).comp tendsto_snd).prodMk_nhds
    (monotone_joint_limit F f hmono hf hpoint x)).mono_right (nhds_le_uniformity _)

private lemma standardized_gamma_cdf_limit :
    TendstoLocallyUniformly
      (fun (a : ℕ) (z : ℝ) => cdf ((gammaMeasure ((a : ℝ) + 1) 1).map
        (fun x : ℝ => (Real.sqrt ((a : ℝ) + 1))⁻¹ * (x - ((a : ℝ) + 1)))) z)
      (cdf (gaussianReal 0 1)) atTop := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX (i : ℕ) : HasLaw (X i) (expMeasure 1) P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hindep : iIndepFun X P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hident (i : ℕ) := (hX i).identDistrib (hX 0)
  have hid := (hX 0).identDistrib (HasLaw.id (μ := expMeasure 1))
  have hmem : MemLp (X 0) 2 P := hid.memLp_iff.2
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (unit_exp_moment 2).1)
  have hmean : (∫ ω, X 0 ω ∂P) = 1 := by
    rw [(hX 0).integral_eq]
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using (unit_exp_moment 1).2
  have hsecond : (∫ ω, X 0 ω ^ 2 ∂P) = 2 := by
    have hh := (hid.comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2))).integral_eq
    simp only [Function.comp_apply, id_eq] at hh
    exact hh.trans (unit_exp_moment 2).2
  have hvar : Var[X 0; P] = 1 := by
    rw [variance_eq_sub hmem]
    simp only [Pi.pow_apply, hmean, hsecond]
    norm_num
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := X) (P := P) (Y := id) (P' := gaussianReal 0 1)
    (by simpa only [hvar, Real.toNNReal_one] using (HasLaw.id (μ := gaussianReal 0 1)))
    hmem hindep hident
  -- The convolution induction identifies the normalized sum with Gamma(a+1).
  apply monotone_locally_uniform _ _ (fun a => monotone_cdf _) normal_cdf_continuous
  intro z
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hclt.tendsto.comp (tendsto_add_atTop_nat 1))
    (E := Iic z) (by
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Iic, measure_singleton])
  have heq (a : ℕ) : P.map (fun ω => (Real.sqrt (a + 1 : ℕ))⁻¹ *
      ((∑ i ∈ Finset.range (a + 1), X i ω) - (a + 1 : ℕ) * ∫ ω, X 0 ω ∂P)) =
      (gammaMeasure ((a : ℝ) + 1) 1).map
        (fun x : ℝ => (Real.sqrt ((a : ℝ) + 1))⁻¹ * (x - ((a : ℝ) + 1))) := by
    rw [hmean, mul_one]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← (sum_exp_hasLaw P X hX hindep a).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have ht' : Tendsto (fun a => (P.map (fun ω => (Real.sqrt (a + 1 : ℕ))⁻¹ *
    ((∑ i ∈ Finset.range (a + 1), X i ω) - (a + 1 : ℕ) * ∫ ω, X 0 ω ∂P))) (Iic z))
      atTop (𝓝 ((gaussianReal 0 1) (Iic z))) := by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at ht
    convert! ht using 1
  simp only [heq] at ht'
  have hr := (ENNReal.tendsto_toReal (by simp : gaussianReal 0 1 (Iic z) ≠ ⊤)).comp ht'
  let aProb (a : ℕ) : IsProbabilityMeasure (gammaMeasure ((a : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  simp only [cdf_eq_real, measureReal_def]
  convert! hr using 1

private lemma standardized_gamma_cdf_eq (a : ℕ) (z : ℝ) :
    cdf ((gammaMeasure ((a : ℝ) + 1) 1).map
      (fun x : ℝ => (Real.sqrt ((a : ℝ) + 1))⁻¹ * (x - ((a : ℝ) + 1)))) z =
        cdf (gammaMeasure ((a : ℝ) + 1) 1)
          (((a : ℝ) + 1) + Real.sqrt ((a : ℝ) + 1) * z) := by
  let : IsProbabilityMeasure (gammaMeasure ((a : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic, inv_mul_le_iff₀ (by positivity :
    0 < Real.sqrt ((a : ℝ) + 1))]
  exact sub_le_iff_le_add'.trans (by rw [add_comm])

private lemma integerShapeCdf_pointwise (z : ℝ) :
    Tendsto (fun a : ℕ => integerShapeCdf a z) atTop
      (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z))) := by
  -- Centering at a rather than a+1 produces a vanishing shift.
  have htop : Tendsto (fun a : ℕ => (a : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun a : ℕ => ((a : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hratio : Tendsto (fun a : ℕ => 2 * (a : ℝ) / ((a : ℝ) + 1)) atTop (𝓝 2) := by
    convert! ((tendsto_const_nhds (x := 1)).sub hinv).const_mul 2 using 1
    · ext a
      field_simp
      ring
    · norm_num
  have hs : Tendsto (fun a : ℕ => Real.sqrt (2 * (a : ℝ)) /
      Real.sqrt ((a : ℝ) + 1)) atTop (𝓝 (Real.sqrt 2)) := by
    convert! (Real.continuous_sqrt.tendsto 2).comp hratio using 1
    ext a
    exact (Real.sqrt_div (by positivity) _).symm
  have hshift : Tendsto (fun a : ℕ => (Real.sqrt ((a : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htop)
  have hw : Tendsto (fun a : ℕ => (-1 + z * Real.sqrt (2 * (a : ℝ))) /
      Real.sqrt ((a : ℝ) + 1)) atTop (𝓝 (Real.sqrt 2 * z)) := by
    convert! (hs.const_mul z).sub hshift using 1
    · ext a
      simp only [div_eq_mul_inv]
      ring
    · simp only [sub_zero, mul_comm]
  have h := standardized_gamma_cdf_limit.tendsto_comp normal_cdf_continuous.continuousAt hw
  apply h.congr'
  exact Eventually.of_forall fun a => by
    dsimp only
    rw [standardized_gamma_cdf_eq]
    unfold integerShapeCdf
    congr 1
    field_simp
    ring

private lemma integerShapeCdf_monotone (a : ℕ) : Monotone (integerShapeCdf a) := by
  intro z w hzw
  apply monotone_cdf (gammaMeasure ((a : ℝ) + 1) 1)
  gcongr

private lemma integerShapeCdf_locally_uniform :
    TendstoLocallyUniformly integerShapeCdf
      (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) atTop :=
  monotone_locally_uniform _ _ integerShapeCdf_monotone
    (normal_cdf_continuous.comp (continuous_const.mul continuous_id)) integerShapeCdf_pointwise

/-- H `gammaexp`, KH-E44: integer-shape Gamma CDFs converge uniformly on
compact sets to the Gaussian CDF in the paper's normalization. -/
theorem integerShapeCdf_tendstoUniformlyOn_impl (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn integerShapeCdf
      (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) atTop K := by
  -- Continuity and spatial monotonicity upgrade the CLT to compact convergence.
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    integerShapeCdf_locally_uniform.tendstoLocallyUniformlyOn

/-- H `gammaexp` and `int3c`, KH-E44: the same limit holds along an unbounded
integer shape and a convergent moving threshold. -/
theorem integerShapeCdf_tendsto_impl (a : ℕ → ℕ) (z : ℕ → ℝ) (z₀ : ℝ)
    (ha : Tendsto a atTop atTop) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n : ℕ => integerShapeCdf (a n) (z n)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) := by
  -- Apply the joint limit to the moving shape and threshold.
  have h : Tendsto (fun q : ℕ × ℝ => integerShapeCdf q.1 q.2)
      (atTop ×ˢ 𝓝 z₀) (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) :=
    monotone_joint_limit integerShapeCdf
    (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) integerShapeCdf_monotone
    (normal_cdf_continuous.comp (continuous_const.mul continuous_id))
    integerShapeCdf_pointwise z₀
  have hp : Tendsto (fun n => (a n, z n)) atTop (atTop ×ˢ 𝓝 z₀) := ha.prodMk hz
  convert! h.comp hp using 1

namespace IntegerShapeLimit

/-- H `int3c`, KH-E44: affine changes of variables in the two half-lines
express their integrals through the primitive of a normalized density. -/
theorem affine_density_halfline (g F : ℝ → ℝ) (hg : Integrable g)
    (hInt : (∫ x : ℝ, g x) = 1) (hF : ∀ z, F z = ∫ x in Iic z, g x)
    (d b : ℝ) (hd : 0 < d) :
    Integrable (fun x : ℝ => g (d * (b - x))) ∧
      (∫ x in Ioi (0 : ℝ), g (d * (b - x))) = d⁻¹ * F (d * b) ∧
      (∫ x in Iic (0 : ℝ), g (d * (b - x))) = d⁻¹ * (1 - F (d * b)) := by
  -- The affine density is integrable because its slope is nonzero.
  have hi : Integrable (fun x : ℝ => g (d * (b - x))) :=
    (hg.comp_mul_left' hd.ne').comp_sub_left b
  have htotal : (∫ x : ℝ, g (d * (b - x))) = d⁻¹ := by
    rw [integral_sub_left_eq_self (fun u : ℝ => g (d * u)) volume b,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd), smul_eq_mul,
      hInt, mul_one]
  -- The positive half-line becomes the interval below d*b.
  have hInd : (Ioi (0 : ℝ)).indicator (fun x : ℝ => g (d * (b - x))) =
      (fun x : ℝ => (Iio (d * b)).indicator g (d * (b - x))) := by
    funext x
    have hiff : d * (b - x) < d * b ↔ 0 < x := by
      rw [mul_lt_mul_iff_right₀ hd]
      constructor <;> intro h <;> linarith
    simp only [indicator_apply, mem_Ioi, mem_Iio, hiff]
  have hpos : (∫ x in Ioi (0 : ℝ), g (d * (b - x))) =
      d⁻¹ * F (d * b) := by
    rw [← integral_indicator measurableSet_Ioi, hInd,
      integral_sub_left_eq_self (fun u : ℝ => (Iio (d * b)).indicator g (d * u)) volume b,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd), smul_eq_mul,
      integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      hF]
  refine ⟨hi, hpos, ?_⟩
  -- Subtracting the positive half-line gives the complementary tail.
  have hsum := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi, hpos, htotal] at hsum
  change (∫ x in Iic (0 : ℝ), g (d * (b - x))) = _
  linarith only [hsum]

/-- H `int3c`, KH-E44: integer Gamma half-line integrals after affine scaling. -/
theorem gammaPDFReal_affine_halfline (a : ℕ) (d b : ℝ) (hd : 0 < d) :
    Integrable (fun x : ℝ => gammaPDFReal ((a : ℝ) + 1) 1 (d * (b - x))) ∧
      (∫ x in Ioi (0 : ℝ), gammaPDFReal ((a : ℝ) + 1) 1 (d * (b - x))) =
        d⁻¹ * cdf (gammaMeasure ((a : ℝ) + 1) 1) (d * b) ∧
      (∫ x in Iic (0 : ℝ), gammaPDFReal ((a : ℝ) + 1) 1 (d * (b - x))) =
        d⁻¹ * (1 - cdf (gammaMeasure ((a : ℝ) + 1) 1) (d * b)) :=
  affine_density_halfline _ _
    (PathLaws.integrable_gammaPDFReal ((a : ℝ) + 1) 1 (by positivity) zero_lt_one)
    (integral_density_nat a).2 (cdf_gammaMeasure_eq_integral (by positivity) zero_lt_one) d b hd

/-- H `gammaexp`, KH-E44: integer Gamma CDF convergence along any filter with
unbounded shape and convergent threshold. -/
theorem integerShapeCdf_tendsto_filter {ι : Type*} {p : Filter ι}
    (a : ι → ℕ) (z : ι → ℝ) (z₀ : ℝ)
    (ha : Tendsto a p atTop) (hz : Tendsto z p (𝓝 z₀)) :
    Tendsto (fun i => integerShapeCdf (a i) (z i)) p
      (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) := by
  have h : Tendsto (fun q : ℕ × ℝ => integerShapeCdf q.1 q.2)
      (atTop ×ˢ 𝓝 z₀) (𝓝 (cdf (gaussianReal 0 1) (Real.sqrt 2 * z₀))) :=
    monotone_joint_limit integerShapeCdf
      (fun z : ℝ => cdf (gaussianReal 0 1) (Real.sqrt 2 * z)) integerShapeCdf_monotone
      (normal_cdf_continuous.comp (continuous_const.mul continuous_id)) integerShapeCdf_pointwise z₀
  have hp : Tendsto (fun i => (a i, z i)) p (atTop ×ˢ 𝓝 z₀) := ha.prodMk hz
  convert! h.comp hp using 1

/-- H `int3c`, KH-E44: Stirling's sequence separates the factorial ratio in
the integer-shape Gamma prefactor into convergent factors. -/
theorem gamma_factorial_ratio_stirling (n M : ℕ) (hn : 0 < n) (hM : 1 ≤ M)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    s ^ (M - 1) * ((M * n).factorial : ℝ) /
        ((n.factorial : ℝ) ^ M * r ^ (M * n + 1)) =
      (Stirling.stirlingSeq (M * n) / Stirling.stirlingSeq n ^ M) *
        (Real.sqrt (M : ℝ) / r) *
          (s / Real.sqrt (2 * (n : ℝ))) ^ (M - 1) * ((M : ℝ) / r) ^ (M * n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hkn : 0 < M * n := Nat.mul_pos (by omega) hn
  have hfn (a : ℕ) (ha : 0 < a) : (a.factorial : ℝ) =
      Stirling.stirlingSeq a * (Real.sqrt (2 * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a) := by
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    rw [Stirling.stirlingSeq]
    field_simp
  have hsqrt : Real.sqrt (2 * ((M * n : ℕ) : ℝ)) =
      Real.sqrt (M : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul hMR.le]
    congr 1
    push_cast
    ring
  have hpow : (((n : ℝ) / Real.exp 1) ^ n) ^ M =
      ((n : ℝ) / Real.exp 1) ^ (M * n) := by
    rw [← pow_mul, Nat.mul_comm n M]
  have hkpow : (((M * n : ℕ) : ℝ) / Real.exp 1) ^ (M * n) =
      (M : ℝ) ^ (M * n) * ((n : ℝ) / Real.exp 1) ^ (M * n) := by
    rw [← mul_pow]
    congr 1
    push_cast
    ring
  have hsqrtpow : Real.sqrt (2 * (n : ℝ)) ^ M =
      Real.sqrt (2 * (n : ℝ)) ^ (M - 1) * Real.sqrt (2 * (n : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel hM]
  rw [hfn (M * n) hkn, hfn n hn, mul_pow, mul_pow, hpow, hkpow, hsqrt, hsqrtpow,
    div_pow, div_pow, pow_succ]
  have hSn : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    positivity
  field_simp [← inv_pow]
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp

end IntegerShapeLimit
end PathLaws.Gamma

end
