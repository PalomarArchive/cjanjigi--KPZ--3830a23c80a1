module

public import KPZInvariance.Mollified.PathKernelsBase
public import GaussianAnalysis.Analysis.L2Differentiation

public import KPZInvariance.Setting
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import GaussianAnalysis.Operators.SpatialConvolutionAux
public import GaussianAnalysis.Mollifier.Real
public import GaussianAnalysis.Mollifier.OrientedIntervalProperties
public import GaussianAnalysis.Isonormal.JointRepresentative
public import GaussianAnalysis.Exponential.Wick
public import PathLaws.Brownian.VectorFiltration
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.BridgeDisintegration
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Compact

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedPartition
public import KPZInvariance.Frozen.BI.K2PathKernels.ReferencePathLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PathWeight
public import KPZInvariance.Frozen.BI.K2PathKernels.PathWickWeight
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernelDerivative
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathTest
public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathFunctionMemLp
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedSlope
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedHeight
public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedHeightIntegrable
public import KPZInvariance.Frozen.BI.K2PathKernels.RescaleHasCompactSupport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace KPZInvariance

/-! ### Definitions, [BI-3.1] -/


section
open scoped ContDiff

/-- A common finite-measure support and a quadratic remainder give an L² derivative;
used for the frozen-path translations in [BI-3.1]. -/
theorem hasDerivAt_L2_of_finite_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℝ → Lp ℝ 2 μ)
    (D : Lp ℝ 2 μ) (y C : ℝ) (K : Set α) (hK : MeasurableSet K) (hKfinite : μ K < ⊤)
    (hb : ∀ᶠ t in 𝓝 y, ∀ᵐ x ∂μ,
      ‖(F t - F y - (t - y) • D) x‖ ≤
        C * ‖t - y‖ ^ 2 * K.indicator (fun _ => (1 : ℝ)) x) :
    HasDerivAt F D y :=
  GaussianAnalysis.hasDerivAt_L2_of_finite_indicator μ F D y C K hK hKfinite hb

/-- Spatial translation differentiates any smooth compactly supported
frozen-path test in L²; the repeated kernel differentiation in [BI-5.2]. -/
theorem hasDerivAt_frozenPathTest_translate (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (a : ℝ) :
    HasDerivAt (fun b => frozenPathTest s T f hf.continuous hc (X + ContinuousMap.const _ b))
      (frozenPathTest s T (deriv f) (hf.continuous_deriv (by simp)) hc.deriv
        (X + ContinuousMap.const _ a)) a := by
  have hco (Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      (frozenPathTest s T f hf.continuous hc Y : ℝ × ℝ → ℝ) =ᵐ[volume]
        frozenPathFunction s T f Y := MemLp.coeFn_toLp _
  have hcod (Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      (frozenPathTest s T (deriv f) (hf.continuous_deriv (by simp)) hc.deriv Y : ℝ × ℝ → ℝ) =ᵐ[volume]
        frozenPathFunction s T (deriv f) Y := MemLp.coeFn_toLp _
  have hdf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hc.deriv.deriv.exists_bound_of_continuous
    (hdf.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hl (u v : ℝ) : ‖deriv f v - deriv f u‖ ≤ C * ‖v - u‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hdf.differentiable (by simp) t) (fun t _ => hC t)
      (mem_univ u) (mem_univ v)
  let K := Icc s (s + (T : ℝ)) ×ˢ Icc (-(‖X‖ + |a| + 1 + R)) (‖X‖ + |a| + 1 + R)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let F := fun b => frozenPathTest s T f hf.continuous hc (X + ContinuousMap.const _ b)
  let D := frozenPathTest s T (deriv f) hdf.continuous hc.deriv (X + ContinuousMap.const _ a)
  -- Every nearby translated path and its derivative share a compact support.
  have hz (b : ℝ) (hb : |b - a| < 1) (q : ℝ × ℝ)
      (ht : q ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ)) (hq : q ∉ K) :
      X.IccExtend T.2 (s + T - q.1) + b - q.2 ∉ tsupport f := by
    intro hm
    apply hq
    have hb' : |b| ≤ |a| + 1 := by
      have hh := abs_add_le (b - a) a
      rw [sub_add_cancel] at hh
      linarith only [hh, hb]
    have hx : ‖X.IccExtend T.2 (s + T - q.1)‖ ≤ ‖X‖ := X.norm_coe_le_norm _
    have hr := hR _ hm
    have htri := norm_sub_le (X.IccExtend T.2 (s + T - q.1) + b)
      (X.IccExtend T.2 (s + T - q.1) + b - q.2)
    rw [sub_sub_cancel] at htri
    have hsum := norm_add_le (X.IccExtend T.2 (s + T - q.1)) b
    have hq2 : |q.2| ≤ ‖X‖ + |a| + 1 + R := by
      rw [Real.norm_eq_abs] at htri
      rw [Real.norm_eq_abs b] at hsum
      linarith only [htri, hsum, hx, hr, hb']
    exact ⟨⟨ht.1.1.le, ht.1.2.le⟩, abs_le.mp hq2⟩
  apply hasDerivAt_L2_of_finite_indicator volume F D a C K hK.measurableSet hK.measure_lt_top
  filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
  have hb' : |b - a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hb
  have ha' : |a - a| < 1 := by simp only [sub_self, abs_zero, zero_lt_one]
  filter_upwards [Lp.coeFn_sub (F b - F a) ((b - a) • D),
    Lp.coeFn_sub (F b) (F a), Lp.coeFn_smul (b - a) D,
    (hco (X + ContinuousMap.const _ b)),
    (hco (X + ContinuousMap.const _ a)),
    (hcod (X + ContinuousMap.const _ a))]
    with q h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have he (c : ℝ) (r : ℝ) : (X + ContinuousMap.const _ c).IccExtend T.2 r =
      X.IccExtend T.2 r + c := rfl
  by_cases ht : q ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ)
  · simp only [frozenPathFunction, indicator_of_mem ht, he]
    by_cases hq : q ∈ K
    · rw [indicator_of_mem hq, mul_one]
      have hh := GaussianAnalysis.taylor_bound_of_deriv_lipschitz hC0
        (fun t => (hf.differentiable (by simp) t).hasDerivAt) hl
        (X.IccExtend T.2 (s + T - q.1) + a - q.2)
        (X.IccExtend T.2 (s + T - q.1) + b - q.2)
      have heq : (X.IccExtend T.2 (s + T - q.1) + b - q.2) -
          (X.IccExtend T.2 (s + T - q.1) + a - q.2) = b - a := by ring
      simpa only [heq] using hh
    · rw [indicator_of_notMem hq, mul_zero,
        image_eq_zero_of_notMem_tsupport (hz b hb' q ht hq),
        image_eq_zero_of_notMem_tsupport (hz a ha' q ht hq),
        image_eq_zero_of_notMem_tsupport (fun h => hz a ha' q ht hq (tsupport_deriv_subset h))]
      simp only [sub_self, mul_zero, norm_zero, le_refl]
  · simp only [frozenPathFunction, indicator_of_notMem ht, sub_self, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (indicator_nonneg (fun _ _ => zero_le_one) q)

/-- Translation preserves the squared spatial L² norm; [BI-3.1]. -/
theorem norm_sq_reflectedTranslate (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (a : ℝ) :
    Integrable (fun z => f z ^ 2) ∧
    ‖GaussianAnalysis.reflectedTranslateL2 f hf hc a‖ ^ 2 = ∫ z, f z ^ 2 := by
  refine ⟨(hf.memLp_of_hasCompactSupport hc (p := 2)).integrable_sq, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (GaussianAnalysis.reflectedTranslateL2 f hf hc a : ℝ → ℝ) =ᵐ[volume]
      fun z => f (a - z) := MemLp.coeFn_toLp _
  calc
    _ = ∫ z, f (a - z) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      simp only [hz, RCLike.inner_apply, conj_trivial, pow_two]
    _ = ∫ z, f z ^ 2 := integral_sub_left_eq_self (fun z => f z ^ 2) volume a

/-- The fundamental theorem of calculus bounds spatial L² translates by the
L² norm of their derivative; [BI-3.1]. -/
theorem norm_sub_reflectedTranslate_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (a b : ℝ) :
    Integrable (fun z => deriv f z ^ 2) ∧
    ‖GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc a -
      GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc b‖ ≤
        Real.sqrt (∫ z, deriv f z ^ 2) * ‖a - b‖ := by
  have hd := hf.continuous_deriv (by simp)
  refine ⟨(hd.memLp_of_hasCompactSupport hc.deriv (p := 2)).integrable_sq, ?_⟩
  have hn (y : ℝ) : ‖GaussianAnalysis.reflectedTranslateL2 (deriv f) hd hc.deriv y‖ =
      Real.sqrt (∫ z, deriv f z ^ 2) := by
    rw [← (norm_sq_reflectedTranslate (deriv f) hd hc.deriv y).2,
      Real.sqrt_sq_eq_abs, abs_norm]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (GaussianAnalysis.hasDerivAt_reflectedTranslateL2 hf hc y).hasDerivWithinAt)
    (fun y _ => (hn y).le) (mem_univ b) (mem_univ a)

/-- Spatial L² translation estimates integrate over a finite time band; [BI-3.1]. -/
theorem norm_sub_timeBand_test_le (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (A B : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hA : (A : ℝ × ℝ → ℝ) =ᵐ[volume] ((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (X.IccExtend T.2 (s + T - q.1) - q.2))))
    (hB : (B : ℝ × ℝ → ℝ) =ᵐ[volume] ((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (Y.IccExtend T.2 (s + T - q.1) - q.2)))) :
    Integrable (fun z => deriv f z ^ 2) ∧
    ‖A - B‖ ≤
      Real.sqrt T * Real.sqrt (∫ z, deriv f z ^ 2) * ‖X - Y‖ := by
  refine ⟨((hf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
    (p := 2)).integrable_sq, ?_⟩
  let H := fun r => ‖GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc
      (X.IccExtend T.2 (s + T - r)) -
    GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc (Y.IccExtend T.2 (s + T - r))‖ ^ 2
  let C := Real.sqrt (∫ z, deriv f z ^ 2) * ‖X - Y‖
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hH : Continuous H := by
    apply Continuous.pow
    apply Continuous.norm
    exact ((GaussianAnalysis.contDiff_reflectedTranslateL2 hf hc).continuous.comp
      ((X.IccExtend T.2).continuous.comp (continuous_const.sub continuous_id))).sub
      ((GaussianAnalysis.contDiff_reflectedTranslateL2 hf hc).continuous.comp
        ((Y.IccExtend T.2).continuous.comp (continuous_const.sub continuous_id)))
  have hb (r : ℝ) : H r ≤ C ^ 2 := by
    have he : ‖X.IccExtend T.2 (s + T - r) - Y.IccExtend T.2 (s + T - r)‖ ≤ ‖X - Y‖ :=
      (X - Y).norm_coe_le_norm _
    have hh := (norm_sub_reflectedTranslate_le f hf hc
      (X.IccExtend T.2 (s + T - r)) (Y.IccExtend T.2 (s + T - r))).2.trans
      (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hX := (memLp_congr_ae hA).mp (Lp.memLp A)
  have hY := (memLp_congr_ae hB).mp (Lp.memLp B)
  have hi := (hX.sub hY).integrable_sq
  simp only [Pi.sub_apply] at hi
  rw [Measure.volume_eq_prod] at hi
  have hid : ‖A - B‖ ^ 2 = ∫ q, (((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (X.IccExtend T.2 (s + T - q.1) - q.2))) q - ((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (Y.IccExtend T.2 (s + T - q.1) - q.2))) q) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub A B, hA, hB] with q hq hx hy
    change (A - B) q * (A - B) q = _
    rw [hq, Pi.sub_apply]
    rw [hx, hy, pow_two]
  have hs (r : ℝ) : (∫ z, (((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (X.IccExtend T.2 (s + T - q.1) - q.2))) (r,z) - ((Ioo s (s + T) ×ˢ (univ : Set ℝ)).indicator (fun q : ℝ × ℝ => f (Y.IccExtend T.2 (s + T - q.1) - q.2))) (r,z)) ^ 2) =
      (Ioo s (s + T)).indicator H r := by
    by_cases hr : r ∈ Ioo s (s + T)
    · rw [indicator_of_mem hr]
      dsimp only [H]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      have htx : (GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc (X.IccExtend T.2 (s + T - r)) : ℝ → ℝ) =ᵐ[volume]
          fun z => f (X.IccExtend T.2 (s + T - r) - z) := MemLp.coeFn_toLp _
      have hty : (GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc (Y.IccExtend T.2 (s + T - r)) : ℝ → ℝ) =ᵐ[volume]
          fun z => f (Y.IccExtend T.2 (s + T - r) - z) := MemLp.coeFn_toLp _
      filter_upwards [htx, hty, Lp.coeFn_sub
        (GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc (X.IccExtend T.2 (s + T - r)))
        (GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc (Y.IccExtend T.2 (s + T - r)))] with z hx hy hz
      have hp : (r,z) ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ z⟩
      simp only [indicator_of_mem hp, hz, Pi.sub_apply,
        RCLike.inner_apply, conj_trivial, hx, hy, pow_two]
    · rw [indicator_of_notMem hr]
      have hz (z : ℝ) : (r,z) ∉ Ioo s (s + T) ×ˢ (univ : Set ℝ) := fun h => hr h.1
      simp only [indicator_of_notMem (hz _), sub_self, zero_pow (by decide : 2 ≠ 0), integral_zero]
  have hn : ‖A - B‖ ^ 2 ≤ (T : ℝ) * C ^ 2 := by
    rw [hid, Measure.volume_eq_prod, integral_prod _ hi]
    simp_rw [hs]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (NNReal.coe_nonneg T))]
    calc
      _ ≤ ∫ r in s..s + (T : ℝ), C ^ 2 := intervalIntegral.integral_mono_on
        (le_add_of_nonneg_right (NNReal.coe_nonneg T)) (hH.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun r _ => hb r)
      _ = (T : ℝ) * C ^ 2 := by simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  have hsqrt := Real.sq_sqrt (NNReal.coe_nonneg T)
  have hp : 0 ≤ Real.sqrt T * C := mul_nonneg (Real.sqrt_nonneg _) hC
  have heq : (T : ℝ) * C ^ 2 = (Real.sqrt T * C) ^ 2 := by
    calc
      _ = (Real.sqrt T) ^ 2 * C ^ 2 := by rw [hsqrt]
      _ = (Real.sqrt T * C) ^ 2 := (mul_pow _ _ 2).symm
  rw [heq] at hn
  have hfinal : ‖A - B‖ ≤ Real.sqrt T * C := (sq_le_sq₀ (norm_nonneg _) hp).mp hn
  simpa only [C, mul_assoc] using hfinal

private theorem orientedInterval_translate (y v z : ℝ) :
    GaussianAnalysis.orientedInterval (y - v) z - GaussianAnalysis.orientedInterval (-v) z =
      GaussianAnalysis.orientedInterval y (z + v) := by
  by_cases h1 : 0 < z <;> by_cases h2 : z ≤ y-v <;> by_cases h3 : z ≤ -v <;>
    by_cases h4 : 0 < z+v <;> by_cases h5 : z+v ≤ y <;>
    simp_all [GaussianAnalysis.orientedInterval, mem_Ioc] <;> linarith

private theorem measurable_orientedInterval :
    Measurable (fun p : ℝ × ℝ => GaussianAnalysis.orientedInterval p.1 p.2) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 0} :=
    (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  exact (measurable_const.ite h1 measurable_const).sub (measurable_const.ite h2 measurable_const)

/-- The smoothed interval is the Bochner average of Brownian interval increments;
this is the literal convolution step in [BI-3.1]. -/
theorem integral_orientedIntervalTest (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    Integrable (fun v => φ.rescale ε v • (GaussianAnalysis.orientedIntervalTest (y - v) -
      GaussianAnalysis.orientedIntervalTest (-v))) ∧
    (∫ v, φ.rescale ε v • (GaussianAnalysis.orientedIntervalTest (y - v) -
      GaussianAnalysis.orientedIntervalTest (-v))) = φ.intervalTest ε y := by
  let J := fun v => φ.rescale ε v • (GaussianAnalysis.orientedIntervalTest (y - v) -
    GaussianAnalysis.orientedIntervalTest (-v))
  have hi : Integrable J := by
    apply ((φ.rescale_properties_provider ε).1.continuous.smul
      ((GaussianAnalysis.continuous_orientedIntervalTest.comp (continuous_const.sub continuous_id)).sub
        (GaussianAnalysis.continuous_orientedIntervalTest.comp continuous_neg))).integrable_of_hasCompactSupport
    exact (rescale_hasCompactSupport φ ε).smul_right
  let H : ℝ × ℝ → ℝ := fun q => φ.rescale ε q.1 *
    (GaussianAnalysis.orientedInterval (y - q.1) q.2 - GaussianAnalysis.orientedInterval (-q.1) q.2)
  have hm : Measurable H := ((φ.rescale_properties_provider ε).1.continuous.measurable.comp measurable_fst).mul
    ((measurable_orientedInterval.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).sub
      (measurable_orientedInterval.comp (measurable_fst.neg.prodMk measurable_snd)))
  have hr (v : ℝ) : (J v : ℝ → ℝ) =ᵐ[volume] fun z => H (v,z) := by
    filter_upwards [Lp.coeFn_smul (φ.rescale ε v)
      (GaussianAnalysis.orientedIntervalTest (y-v) - GaussianAnalysis.orientedIntervalTest (-v)),
      Lp.coeFn_sub (GaussianAnalysis.orientedIntervalTest (y-v)) (GaussianAnalysis.orientedIntervalTest (-v)),
      (GaussianAnalysis.orientedIntervalTest_properties_provider (y-v) 0).1,
      (GaussianAnalysis.orientedIntervalTest_properties_provider (-v) 0).1] with z h1 h2 h3 h4
    simp only [J, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul, H]
  refine ⟨hi, Lp.ext ?_⟩
  have he := GaussianAnalysis.integral_l2_coeFn volume volume J H hi hm.stronglyMeasurable hr
  filter_upwards [he, (φ.tests_coeFn_provider ε y).2] with z hz hz'
  rw [hz.2, hz']
  change (∫ v, φ.rescale ε v * (GaussianAnalysis.orientedInterval (y-v) z - GaussianAnalysis.orientedInterval (-v) z)) = _
  simp_rw [orientedInterval_translate]
  calc
    _ = ∫ v, φ.rescale ε (-v) * GaussianAnalysis.orientedInterval y (z + -v) :=
      (integral_neg_eq_self (fun v => φ.rescale ε v * GaussianAnalysis.orientedInterval y (z + v)) volume).symm
    _ = φ.intervalFunction ε y z := by
      change (∫ v, φ.rescale ε (-v) * GaussianAnalysis.orientedInterval y (z + -v)) =
        ∫ v, φ.rescale ε v * GaussianAnalysis.orientedInterval y (z - v)
      apply integral_congr_ae
      filter_upwards with v
      rw [(φ.rescale_properties_provider ε).2.1 v, sub_eq_add_neg]

/-- Sectionwise versions with pointwise derivatives agree with the L² derivative;
used for the smooth Brownian slope in [BI-3.1]. -/
theorem ae_derivative_of_L2_derivative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → Lp ℝ 2 P) (f : ℝ → Ω → ℝ) (d : Ω → ℝ)
    (y : ℝ) (D : Lp ℝ 2 P) (hF : ∀ x, (F x : Ω → ℝ) =ᵐ[P] f x)
    (hD : HasDerivAt F D y) (hd : ∀ ξ, HasDerivAt (fun x => f x ξ) (d ξ) y) :
    d =ᵐ[P] (D : Ω → ℝ) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall (fun n => by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity)⟩
  let V : ℕ → Lp ℝ 2 P := fun n => (t n)⁻¹ • (F (y + t n) - F y)
  have hV : Tendsto V atTop (𝓝 D) := hD.tendsto_slope_zero_right.comp ht
  obtain ⟨ns, hns, hnsAE⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hr (n : ℕ) : (V n : Ω → ℝ) =ᵐ[P] fun ξ => (t n)⁻¹ * (f (y + t n) ξ - f y ξ) := by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (F (y + t n) - F y),
      Lp.coeFn_sub (F (y + t n)) (F y), hF (y + t n), hF y] with ξ h1 h2 h3 h4
    simp only [V, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul]
  filter_upwards [hnsAE, ae_all_iff.mpr hr] with ξ hξ hrep
  have hscalar := ((hd ξ).tendsto_slope_zero_right.comp ht).comp hns.tendsto_atTop
  exact (tendsto_nhds_unique (hξ.congr' (Eventually.of_forall (fun n => hrep (ns n)))) hscalar).symm

end

end KPZInvariance
