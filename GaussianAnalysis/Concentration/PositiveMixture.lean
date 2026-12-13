module

public import GaussianAnalysis.Frozen.BI.A7PositiveMixture.IsGaussianExponentialMixture
public import GaussianAnalysis.Frozen.BI.A7PositiveMixture.MixtureValueGoodSet
public import GaussianAnalysis.Frozen.BI.A7PositiveMixture.MixtureGradientGoodSet

public import GaussianAnalysis.Exponential.Wick
public import GaussianAnalysis.Concentration.LogSumExp
public import GaussianAnalysis.Concentration.DistanceTail
public import GaussianAnalysis.Concentration.NegativeMoment
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public import GaussianAnalysis.Concentration.PositiveMixtureAux

/-! # Positive Gaussian exponential mixtures

The smoothness, good-set concentration, inverse moments and Fatou passage
used in [BI-4.3]. The definitions and provider types match approved group A7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter TopologicalSpace
open scoped Topology ContDiff ENNReal

universe u v

namespace GaussianAnalysis

/-- A probability mixture of bounded Hilbert kernels is everywhere positive
and smooth, with a smooth convex logarithm, as used for `z_m` in [BI-4.3].
The guarded graph supplies integrability at every coordinate. -/
theorem exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → E) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R) :
    ∃ z : E → ℝ,
      IsGaussianExponentialMixture ν k z ∧
      (∀ b, 0 < z b) ∧
      ContDiff ℝ ∞ z ∧
      ContDiff ℝ ∞ (fun b => Real.log (z b)) ∧
      ConvexOn ℝ Set.univ (fun b => Real.log (z b)) := by
  let e : E → A → ℝ := fun b a => Real.exp (inner ℝ (k a) b - ‖k a‖ ^ 2 / 2)
  let z : E → ℝ := fun b => ∫ a, e b a ∂ν
  have hi (b : E) : Integrable (e b) ν := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_exp_inner_smul ν k hk R hbound (fun _ => (1 : ℝ))
        stronglyMeasurable_const 1 (fun _ => by simp) b
  have hpos (b : E) : 0 < z b := integral_exp_pos (hi b)
  have hs : ContDiff ℝ ∞ z := contDiff_integral_exp_inner ν k hk R hR hbound
  refine ⟨z, fun b => ⟨hi b, rfl⟩, hpos, hs, ?_, ?_⟩
  · exact hs.log (fun b => (hpos b).ne')
  · -- Normalize the two positive integrands and integrate weighted AM-GM.
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hsplit (t : A) : e (a • x + b • y) t = e x t ^ a * e y t ^ b := by
      dsimp only [e]
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination (‖k t‖ ^ 2 / 2) * hab
    have hK : 0 < z x ^ a * z y ^ b :=
      mul_pos (Real.rpow_pos_of_pos (hpos x) a) (Real.rpow_pos_of_pos (hpos y) b)
    have hmajor (t : A) : e (a • x + b • y) t ≤
        (z x ^ a * z y ^ b) * (a * (e x t / z x) + b * (e y t / z y)) := by
      have hx : 0 < e x t := Real.exp_pos _
      have hy : 0 < e y t := Real.exp_pos _
      have heq : e (a • x + b • y) t =
          (z x ^ a * z y ^ b) * ((e x t / z x) ^ a * (e y t / z y) ^ b) := by
        rw [hsplit, Real.div_rpow hx.le (hpos x).le,
          Real.div_rpow hy.le (hpos y).le]
        rw [div_mul_div_comm]
        exact (mul_div_cancel₀ _ hK.ne').symm
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted ha hb
          (div_nonneg hx.le (hpos x).le) (div_nonneg hy.le (hpos y).le) hab) hK.le
    have hright : Integrable
        (fun t => (z x ^ a * z y ^ b) * (a * (e x t / z x) + b * (e y t / z y))) ν :=
      (((hi x).div_const (z x)).const_mul a |>.add
        (((hi y).div_const (z y)).const_mul b)).const_mul _
    have hmain : z (a • x + b • y) ≤ z x ^ a * z y ^ b := by
      have hm := integral_mono (hi _) hright hmajor
      rw [integral_const_mul, integral_add
        (((hi x).div_const (z x)).const_mul a)
        (((hi y).div_const (z y)).const_mul b),
        integral_const_mul, integral_const_mul, integral_div, integral_div] at hm
      change z (a • x + b • y) ≤
        (z x ^ a * z y ^ b) * (a * (z x / z x) + b * (z y / z y)) at hm
      simpa only [div_self (hpos x).ne', div_self (hpos y).ne', mul_one, hab] using hm
    calc Real.log (z (a • x + b • y))
        ≤ Real.log (z x ^ a * z y ^ b) := Real.log_le_log (hpos _) hmain
      _ = a • Real.log (z x) + b • Real.log (z y) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne'
          (Real.rpow_pos_of_pos (hpos y) b).ne', Real.log_rpow (hpos x),
          Real.log_rpow (hpos y), smul_eq_mul, smul_eq_mul]



/-- Differentiation of the bounded exponential mixture gives the integrable
kernel insertion; the logarithmic gradient divides by the positive value.
These are the derivatives used on the good set in [BI-4.3]. -/
theorem hasGradientAt_gaussianExponentialMixture_provider
    {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → E) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (z : E → ℝ) (hz : IsGaussianExponentialMixture ν k z) (b : E) :
    Integrable (fun a =>
      wickExp (fun h x : E => inner ℝ h x) (k a) b • k a) ν ∧
    HasGradientAt z
      (∫ a, wickExp (fun h x : E => inner ℝ h x) (k a) b • k a ∂ν) b ∧
    gradient (fun x => Real.log (z x)) b = (z b)⁻¹ • gradient z b := by
  -- The vector insertion is integrable by the bounded-kernel majorant.
  have hi := integrable_exp_inner_smul ν k hk R hbound k hk.stronglyMeasurable R hbound b
  have hg : HasGradientAt z
      (∫ a, wickExp (fun h x : E => inner ℝ h x) (k a) b • k a ∂ν) b := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := hasFDerivAt_integral_exp_inner_smul ν k hk R hR hbound
      (fun _ => (1 : ℝ)) stronglyMeasurable_const 1 (fun _ => by simp) b
    have heq : z = fun x => ∫ a,
        Real.exp (inner ℝ (k a) x - ‖k a‖ ^ 2 / 2) • (1 : ℝ) ∂ν := by
      funext x
      rw [(hz x).2]
      simp only [wickExp, smul_eq_mul, mul_one]
    rw [heq]
    convert hd using 1
    change (innerSL ℝ) (∫ a, Real.exp (inner ℝ (k a) b - ‖k a‖ ^ 2 / 2) • k a ∂ν) = _
    rw [← (innerSL ℝ).integral_comp_comm hi]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      ext y
      simp only [map_smul, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, mul_one]
      rfl
  -- Positivity identifies the derivative of the logarithm.
  obtain ⟨z₀, hz₀, hpos₀, _, _, _⟩ :=
    exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider ν k hk R hR hbound
  have heq : z = z₀ := funext fun x => (hz x).2.trans (hz₀ x).2.symm
  have hpos : 0 < z b := heq ▸ hpos₀ b
  have hlog : HasGradientAt (fun x => Real.log (z x))
      ((z b)⁻¹ • gradient z b) b := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, hg.gradient]
    exact hg.hasFDerivAt.log hpos.ne'
  exact ⟨hi, hg, hlog.gradient⟩



/-- A nonnegative mean-one random variable with second moment at most `C2`
has probability at least `1 / (4 * C2)` of being at least one half.
This is the Cauchy--Schwarz good-set estimate in [BI-4.3]. -/
theorem measureReal_mixtureValueGoodSet_ge_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Ω → ℝ) (hz : Measurable z) (hnonneg : ∀ᵐ η ∂P, 0 ≤ z η)
    (hint : Integrable z P) (hsq : Integrable (fun η => z η ^ 2) P)
    (hmean : (∫ η, z η ∂P) = 1)
    (C2 : ℝ) (hC2 : 0 < C2) (hsecond : (∫ η, z η ^ 2 ∂P) ≤ C2) :
    1 / (4 * C2) ≤ P.real (mixtureValueGoodSet z) := by
  let s := mixtureValueGoodSet z
  have hs : MeasurableSet s := hz measurableSet_Ici
  -- At most one half of the mean comes from the complement of the good set.
  have hc : (∫ η in sᶜ, z η ∂P) ≤ 1 / 2 := by
    calc (∫ η in sᶜ, z η ∂P) ≤ ∫ _ in sᶜ, (1 : ℝ) / 2 ∂P :=
        setIntegral_mono_on hint.integrableOn (integrable_const _) hs.compl
          (fun η hη => le_of_lt (lt_of_not_ge hη))
      _ ≤ 1 / 2 := by
        rw [setIntegral_const, smul_eq_mul]
        have hm : P.real sᶜ ≤ 1 := measureReal_le_one
        linarith only [hm]
  have hhalf : 1 / 2 ≤ ∫ η in s, z η ∂P := by
    have hm := integral_add_compl hs hint
    rw [hmean] at hm
    linarith only [hc, hm]
  -- Cauchy--Schwarz on the good set bounds its share of the mean.
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := P.restrict s) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    (ae_restrict_of_ae hnonneg) (ae_of_all _ fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (by simpa using (memLp_two_iff_integrable_sq
      (hint.integrableOn (s := s)).aestronglyMeasurable).2 hsq.integrableOn)
    (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ, ← Real.sqrt_eq_rpow] at hcs
  have hsq0 : 0 ≤ ∫ η in s, z η ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hm0 : 0 ≤ P.real s := measureReal_nonneg
  have hcs2 : (∫ η in s, z η ∂P) ^ 2 ≤ (∫ η in s, z η ^ 2 ∂P) * P.real s := by
    calc (∫ η in s, z η ∂P) ^ 2
        ≤ (Real.sqrt (∫ η in s, z η ^ 2 ∂P) * Real.sqrt (P.real s)) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hhalf]) hcs 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hsq0, Real.sq_sqrt hm0]
  have hsecond' : (∫ η in s, z η ^ 2 ∂P) ≤ C2 :=
    (setIntegral_le_integral hsq (ae_of_all _ fun _ => sq_nonneg _)).trans hsecond
  rw [div_le_iff₀ (by positivity : 0 < 4 * C2)]
  nlinarith only [hhalf, hcs2, mul_le_mul_of_nonneg_right hsecond' hm0]



/-- Markov's inequality removes the large-gradient event from the value
good set. The remaining set in [BI-4.3] is closed and has Gaussian measure
at least `1 / (8 * C2)`. The gradient budget allows `Cgrad = 0`. -/
theorem isClosed_mixtureGradientGoodSet_and_measureReal_ge_provider
    {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (z : E → ℝ) (hz : ContDiff ℝ 1 z) (hnonneg : ∀ b, 0 ≤ z b)
    (hint : Integrable z (stdGaussian E))
    (hsq : Integrable (fun b => z b ^ 2) (stdGaussian E))
    (hgrad : Integrable (fun b => ‖gradient z b‖ ^ 2) (stdGaussian E))
    (hmean : (∫ b, z b ∂stdGaussian E) = 1)
    (C2 Cgrad b0 : ℝ) (hC2 : 0 < C2) (hb0 : 0 < b0)
    (hsecond : (∫ b, z b ^ 2 ∂stdGaussian E) ≤ C2)
    (hgradient : (∫ b, ‖gradient z b‖ ^ 2 ∂stdGaussian E) ≤ Cgrad)
    (hbudget : Cgrad / b0 ^ 2 ≤ 1 / (8 * C2)) :
    IsClosed (mixtureGradientGoodSet z b0) ∧
    1 / (8 * C2) ≤ (stdGaussian E).real (mixtureGradientGoodSet z b0) := by
  have hgc : Continuous (gradient z) :=
    (toDual ℝ E).symm.continuous.comp (hz.continuous_fderiv one_ne_zero)
  have hclosed : IsClosed (mixtureGradientGoodSet z b0) :=
    (isClosed_le continuous_const hz.continuous).inter
      (isClosed_le hgc.norm continuous_const)
  have hval := measureReal_mixtureValueGoodSet_ge_provider (stdGaussian E) z
    hz.continuous.measurable (ae_of_all _ hnonneg) hint hsq hmean C2 hC2 hsecond
  -- Markov removes at most the gradient budget from the value good set.
  let t := {b | ‖gradient z b‖ ≤ b0}
  have ht : MeasurableSet t := (isClosed_le hgc.norm continuous_const).measurableSet
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (stdGaussian E) fun b => sq_nonneg ‖gradient z b‖) hgrad (b0 ^ 2)
  have hsub : tᶜ ⊆ {b | b0 ^ 2 ≤ ‖gradient z b‖ ^ 2} := by
    intro b hb
    have hh : b0 < ‖gradient z b‖ := lt_of_not_ge hb
    exact pow_le_pow_left₀ hb0.le hh.le 2
  have hbad : (stdGaussian E).real tᶜ ≤ Cgrad / b0 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hb0)]
    calc (stdGaussian E).real tᶜ * b0 ^ 2
        ≤ (stdGaussian E).real {b | b0 ^ 2 ≤ ‖gradient z b‖ ^ 2} * b0 ^ 2 :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg _)
      _ ≤ Cgrad := by linarith only [hmarkov, hgradient]
  have hsplit := measureReal_inter_add_sdiff (μ := stdGaussian E)
    (s := mixtureValueGoodSet z) ht
  have hrem : (stdGaussian E).real (mixtureValueGoodSet z \ t) ≤
      (stdGaussian E).real tᶜ := measureReal_mono (fun _ h => h.2)
  refine ⟨hclosed, ?_⟩
  change 1 / (8 * C2) ≤ (stdGaussian E).real (mixtureValueGoodSet z ∩ t)
  have hc : 1 / (4 * C2) = 2 * (1 / (8 * C2)) := by ring
  linarith only [hsplit, hval, hrem, hbad, hbudget, hc]



/-- The canonical coordinates of the standard Gaussian form an isonormal
process, used to apply the Wick-mixture mean identity in [BI-4.3]. -/
theorem isIsonormalProcess_inner_stdGaussian
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsIsonormalProcess (stdGaussian E) (fun h x : E => inner ℝ h x) := by
  have hm (h : E) : MemLp (fun x => inner ℝ h x) 2 (stdGaussian E) :=
    IsGaussian.memLp_dual _ (innerSL ℝ h) 2 (by simp)
  have hmean (h : E) : (∫ x, inner ℝ h x ∂stdGaussian E) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ h)
  refine ⟨fun h => (innerSL ℝ h).measurable, ⟨fun I => ?_⟩,
    fun h => ⟨IsGaussian.integrable_dual _ (innerSL ℝ h), hmean h⟩,
    fun a b f g => ae_of_all _ fun x => by
      simp only [inner_add_left, real_inner_smul_left], fun f g => ?_⟩
  · exact (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
      (ContinuousLinearMap.pi fun i : I => innerSL ℝ (i : E))
  · refine ⟨(hm f).integrable_mul (hm g), ?_⟩
    have hc := covarianceBilin_apply_eq_cov (μ := stdGaussian E)
      IsGaussian.memLp_two_id f g
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply, covariance_eq_sub (hm f) (hm g),
      hmean f, hmean g, mul_zero, sub_zero] at hc
    exact hc.symm

/-- The inverse moments of bounded Gaussian exponential mixtures are bounded
using only the scalar and gradient second-moment bounds and the order `p`.
As required in [BI-4.3], the constant is chosen before the dimension, kernel
bound, and mixing law. Positivity, smoothness, log-convexity and mean one
are consequences of the mixture, rather than extra hypotheses.
The proof uses the existing Gaussian distance-tail and negative-moment APIs. -/
theorem uniform_integral_negative_rpow_gaussianExponentialMixture_provider
    (C2 Cgrad p : ℝ) (hC2 : 0 < C2) (hCgrad : 0 ≤ Cgrad) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        (A : Type v) [MeasurableSpace A]
        (ν : Measure A) [IsProbabilityMeasure ν]
        (k : A → E), Measurable k →
        ∀ (R : ℝ), 0 ≤ R → (∀ a, ‖k a‖ ≤ R) →
        ∀ (z : E → ℝ), IsGaussianExponentialMixture ν k z →
        Integrable (fun b => z b ^ 2) (stdGaussian E) →
        (∫ b, z b ^ 2 ∂stdGaussian E) ≤ C2 →
        Integrable (fun b => ‖gradient z b‖ ^ 2) (stdGaussian E) →
        (∫ b, ‖gradient z b‖ ^ 2 ∂stdGaussian E) ≤ Cgrad →
        Integrable (fun b => z b ^ (-p)) (stdGaussian E) ∧
        (∫ b, z b ^ (-p) ∂stdGaussian E) ≤ C := by
  -- Fix the gradient budget, distance shift and moment constant before the space.
  let b0 := 8 * C2 * Cgrad + 1
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hbudget : Cgrad / b0 ^ 2 ≤ 1 / (8 * C2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hb0) (by positivity : 0 < 8 * C2)]
    have hn : 0 ≤ 8 * C2 * Cgrad := by positivity
    dsimp only [b0]
    nlinarith only [sq_nonneg (8 * C2 * Cgrad), hn]
  let c := 1 / (8 * C2)
  let D := 2 * b0
  let a := (1 / 2 : ℝ) * Real.exp (-D * Real.sqrt (2 * Real.log (1 / c)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : 0 < D := mul_pos two_pos hb0
  have ha : 0 < a := mul_pos (by norm_num) (Real.exp_pos _)
  let C := a ^ (-p) *
    (1 + p * D * Real.sqrt (2 * Real.pi) * Real.exp ((p * D) ^ 2 / 2))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ A _ ν _ k hk R hR hbound z hz hsq hsecond hgrad hgradient
  obtain ⟨z₀, hz₀, hpos₀, hs₀, hlog₀, hconv₀⟩ :=
    exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider ν k hk R hR hbound
  have heq : z₀ = z := funext fun x => (hz₀ x).2.trans (hz x).2.symm
  subst z₀
  -- The accepted Wick-mixture theorem supplies mean one under the standard Gaussian.
  obtain ⟨zW, hzW, hiW, _, _, _, hmW, _⟩ :=
    integral_wick_mixture_and_sq_provider (stdGaussian E)
      (fun h x : E => inner ℝ h x) isIsonormalProcess_inner_stdGaussian
      (by exact measurable_fst.inner measurable_snd) ν k hk R hR hbound
  have heqW : zW =ᵐ[stdGaussian E] z := hzW.mono fun x hx => hx.2.trans (hz x).2.symm
  have hi : Integrable z (stdGaussian E) := hiW.congr heqW
  have hm : (∫ x, z x ∂stdGaussian E) = 1 := (integral_congr_ae heqW).symm.trans hmW
  have hg := isClosed_mixtureGradientGoodSet_and_measureReal_ge_provider z (hs₀.of_le (by simp))
    (fun x => (hpos₀ x).le) hi hsq hgrad hm C2 Cgrad b0 hC2 hb0 hsecond hgradient hbudget
  let S := mixtureGradientGoodSet z b0
  have hS : c ≤ (stdGaussian E).real S := hg.2
  have hSne : S.Nonempty := nonempty_of_measureReal_ne_zero ((hc.trans_le hS).ne')
  -- Convexity gives the tangent lower bound on the closed gradient good set.
  have hlower := mul_exp_neg_mul_infDist_le z hpos₀
    (hlog₀.differentiable (by simp)) hconv₀ S (1 / 2) D hSne (fun x hx => by
      refine ⟨hx.1, ?_⟩
      rw [(hasGradientAt_gaussianExponentialMixture_provider ν k hk R hR hbound z hz x).2.2,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos₀ x))]
      have hv : (z x)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (hpos₀ x)]
        linarith only [(show (1 : ℝ) / 2 ≤ z x from hx.1)]
      exact mul_le_mul hv hx.2 (norm_nonneg _) (by norm_num))
  have htail (u : ℝ) (hu : 0 < u) :
      (stdGaussian E) {x | z x < a * Real.exp (-D * u)} ≤
        ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)) := by
    have hsub : {x | z x < a * Real.exp (-D * u)} ⊆
        {x | u + Real.sqrt (2 * Real.log (1 / c)) ≤ Metric.infDist x S} := by
      intro x hx
      have hdist : Metric.infDist x S > u + Real.sqrt (2 * Real.log (1 / c)) := by
        by_contra hn
        have hd : Metric.infDist x S ≤ u + Real.sqrt (2 * Real.log (1 / c)) := le_of_not_gt hn
        have hh : a * Real.exp (-D * u) ≤ (1 / 2 : ℝ) * Real.exp (-D * Metric.infDist x S) := by
          dsimp only [a]
          rw [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith only [hd, hD]
        exact (not_lt_of_ge ((hlower x).trans' hh)) hx
      exact hdist.le
    exact (measure_mono hsub).trans (stdGaussian_infDist_ge_le S c u hc hS hu)
  have hmoment := (ae_pos_and_negative_moment_of_lower_tail E (stdGaussian E) z a D
    hs₀.continuous.measurable ha hD htail).2 p hp
  exact ⟨hmoment.2.2.2.1, hmoment.2.2.2.2⟩



/-- Fatou transfers a uniform inverse-moment bound along almost sure
convergence of positive random variables, and proves positivity of the
limit before interpreting its negative power. This is the projection-limit
step of [BI-4.3]; the bound is unchanged. -/
theorem ae_pos_and_integral_negative_rpow_le_of_ae_tendsto_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hpos : ∀ n, ∀ᵐ η ∂P, 0 < z n η)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun n => z n η) atTop (𝓝 (Z η)))
    (p C : ℝ) (hp : 0 < p)
    (hint : ∀ n, Integrable (fun η => z n η ^ (-p)) P)
    (hbound : ∀ n, (∫ η, z n η ^ (-p) ∂P) ≤ C) :
    (∀ᵐ η ∂P, 0 < Z η) ∧
    Integrable (fun η => Z η ^ (-p)) P ∧
    (∫ η, Z η ^ (-p) ∂P) ≤ C := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n η => ENNReal.ofReal (z n η ^ (-p))
  have hf (n : ℕ) : AEMeasurable (f n) P := (hint n).aemeasurable.ennreal_ofReal
  have hnn (n : ℕ) : ∀ᵐ η ∂P, 0 ≤ z n η ^ (-p) :=
    (hpos n).mono fun η hη => (Real.rpow_pos_of_pos hη _).le
  have hlin (n : ℕ) : (∫⁻ η, f n η ∂P) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (hnn n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  -- Fatou first controls the extended-real liminf, which detects a zero limit.
  have hfatou : (∫⁻ η, liminf (fun n => f n η) atTop ∂P) ≤ ENNReal.ofReal C :=
    (lintegral_liminf_le' hf).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hlin).frequently)
  have hfinite := ae_lt_top' (AEMeasurable.liminf hf)
    (ne_of_lt (hfatou.trans_lt ENNReal.ofReal_lt_top))
  have hpositive : ∀ᵐ η ∂P, 0 < Z η := by
    filter_upwards [hlim, ae_all_iff.mpr hpos, hfinite] with η hη hpη hfη
    have hnonneg : 0 ≤ Z η := ge_of_tendsto' hη fun n => (hpη n).le
    by_contra hn
    have hzero : Z η = 0 := le_antisymm (le_of_not_gt hn) hnonneg
    have hlim0 : Tendsto (fun n => z n η) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero ▸ hη, Eventually.of_forall hpη⟩
    have hinfty : Tendsto (fun n => f n η) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp
        ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp)).comp hlim0)
    rw [hinfty.liminf_eq] at hfη
    exact (lt_irrefl _ hfη)
  -- At positive limits, the ordinary negative power is continuous.
  have hpowlim : ∀ᵐ η ∂P,
      Tendsto (fun n => f n η) atTop (𝓝 (ENNReal.ofReal (Z η ^ (-p)))) := by
    filter_upwards [hlim, hpositive] with η hη hpη
    exact ENNReal.tendsto_ofReal (hη.rpow_const (Or.inl hpη.ne'))
  have hlimbound : (∫⁻ η, ENNReal.ofReal (Z η ^ (-p)) ∂P) ≤ ENNReal.ofReal C := by
    calc (∫⁻ η, ENNReal.ofReal (Z η ^ (-p)) ∂P)
        = ∫⁻ η, liminf (fun n => f n η) atTop ∂P :=
          lintegral_congr_ae (hpowlim.mono fun _ h => h.liminf_eq.symm)
      _ ≤ _ := hfatou
  have hZnn : ∀ᵐ η ∂P, 0 ≤ Z η ^ (-p) :=
    hpositive.mono fun η hη => (Real.rpow_pos_of_pos hη _).le
  have hZi : Integrable (fun η => Z η ^ (-p)) P :=
    ⟨(hZ.pow_const (-p)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hZnn).mpr (hlimbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hnn 0)).trans (hbound 0)
  refine ⟨hpositive, hZi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hZi hZnn] at hlimbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlimbound


end GaussianAnalysis
