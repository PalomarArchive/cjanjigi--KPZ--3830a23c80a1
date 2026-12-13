module

public import KPZInvariance.Setting
public import KPZInvariance.Mollified.PathKernelsAux
public import KPZInvariance.Mollified.HeightMeasurable
public import GaussianAnalysis.Mollifier.Real
public import GaussianAnalysis.Isonormal.JointRepresentative
public import GaussianAnalysis.Exponential.Wick
public import PathLaws.Brownian.VectorFiltration
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.BridgeDisintegration
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace KPZInvariance

local instance : MeasurableSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := borel _
local instance : BorelSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := ⟨rfl⟩

/-- The test functions represent exactly the frozen-path formulas on the
open time band and vanish outside it; [BI-3.1]. -/
theorem pathKernel_coe_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (pathKernel φ ε s T X : ℝ × ℝ → ℝ) =ᵐ[volume]
      frozenPathFunction s T (φ.rescale ε) X ∧
    (pathKernelDerivative φ ε s T X : ℝ × ℝ → ℝ) =ᵐ[volume]
      frozenPathFunction s T (deriv (φ.rescale ε)) X := by
  exact ⟨(frozenPathFunction_memLp_provider s T (φ.rescale ε)
    (φ.rescale_properties_provider ε).1.continuous (rescale_hasCompactSupport_provider φ ε) X).coeFn_toLp,
    (frozenPathFunction_memLp_provider s T (deriv (φ.rescale ε))
      ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
      (rescale_hasCompactSupport_provider φ ε).deriv X).coeFn_toLp⟩

/-- Agreement with the original noise holds for each fixed path, for both
`k_X` and `k'_X`; there is no simultaneous linearity assertion; [BI-3.1]. -/
theorem path_pairing_eq_ae_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T X) =ᵐ[P]
      S.W (pathKernel φ ε s T X) ∧
    GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T X) =ᵐ[P]
      S.W (pathKernelDerivative φ ε s T X) ∧
    pathWickWeight b S.W φ ε s T X =ᵐ[P]
      GaussianAnalysis.wickExp S.W (pathKernel φ ε s T X) := by
  have hk := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b S.W
    S.white_noise (pathKernel φ ε s T X)).2.2
  have hd := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b S.W
    S.white_noise (pathKernelDerivative φ ε s T X)).2.2
  refine ⟨hk, hd, ?_⟩
  filter_upwards [hk] with ω hω
  unfold pathWickWeight GaussianAnalysis.wickExp
  rw [hω]

section
open scoped ContDiff Convolution

/-- The convolution integrands defining `hε` are integrable on the full
continuous-path carrier; the pinned height is smooth with derivative `uε`;
[BI-3.1]. -/
theorem mollifiedHeight_smooth_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) :
    (∀ y : ℝ, Integrable (fun v => φ.rescale ε v * (B (y - v) - B (-v)))) ∧
    ContDiff ℝ ∞ (mollifiedHeight φ ε B) ∧
    mollifiedHeight φ ε B 0 = 0 ∧
    ∀ y, HasDerivAt (mollifiedHeight φ ε B) (mollifiedSlope φ ε B y) y := by
  have hi (y : ℝ) : Integrable (fun v => φ.rescale ε v * B (y - v)) := by
    apply ((φ.rescale_properties_provider ε).1.continuous.mul
      (B.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    exact (rescale_hasCompactSupport_provider φ ε).mul_right
  -- Split the pinned convolution into its smooth translate and a constant.
  have heq : mollifiedHeight φ ε B =
      fun y => (φ.rescale ε ⋆ (B : ℝ → ℝ)) y - (φ.rescale ε ⋆ (B : ℝ → ℝ)) 0 := by
    funext y
    simp only [mollifiedHeight, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hi y) (hi 0)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun v => by simp only [zero_sub, mul_sub])
  have hs : ContDiff ℝ ∞ (mollifiedHeight φ ε B) := by
    rw [heq]
    exact ((rescale_hasCompactSupport_provider φ ε).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.rescale_properties_provider ε).1
      B.continuous.locallyIntegrable).sub contDiff_const
  refine ⟨mollifiedHeight_integrable_provider φ ε B, hs, ?_, ?_⟩
  · simp only [heq, sub_self]
  · intro y
    exact (hs.differentiable (by simp) y).hasDerivAt

private theorem inner_frozenPathTest (s : ℝ) (T : ℝ≥0)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ v : ℝ, Integrable (fun z =>
      f (X.IccExtend T.2 v - z) * g (Y.IccExtend T.2 v - z))) ∧
    IntervalIntegrable (fun v => ∫ z,
      f (X.IccExtend T.2 v - z) * g (Y.IccExtend T.2 v - z)) volume 0 T ∧
    inner ℝ (frozenPathTest s T f hf hfc X) (frozenPathTest s T g hg hgc Y) =
      ∫ v in (0 : ℝ)..(T : ℝ), ∫ z,
        f (X.IccExtend T.2 v - z) * g (Y.IccExtend T.2 v - z) := by
  let F := frozenPathFunction s T f X
  let G := frozenPathFunction s T g Y
  have hF := frozenPathFunction_memLp_provider s T f hf hfc X
  have hG := frozenPathFunction_memLp_provider s T g hg hgc Y
  have hi : Integrable (fun q => F q * G q) volume := hF.integrable_mul hG
  -- Compactly supported translates give integrability in every spatial section.
  have hspace (v : ℝ) : Integrable (fun z =>
      f (X.IccExtend T.2 v - z) * g (Y.IccExtend T.2 v - z)) := by
    have hfx : (GaussianAnalysis.reflectedTranslateL2 f hf hfc
        (X.IccExtend T.2 v) : ℝ → ℝ) =ᵐ[volume] fun z =>
          f (X.IccExtend T.2 v - z) := MemLp.coeFn_toLp _
    have hgy : (GaussianAnalysis.reflectedTranslateL2 g hg hgc
        (Y.IccExtend T.2 v) : ℝ → ℝ) =ᵐ[volume] fun z =>
          g (Y.IccExtend T.2 v - z) := MemLp.coeFn_toLp _
    apply ((Lp.memLp (GaussianAnalysis.reflectedTranslateL2 f hf hfc
      (X.IccExtend T.2 v))).integrable_mul
        (Lp.memLp (GaussianAnalysis.reflectedTranslateL2 g hg hgc
          (Y.IccExtend T.2 v)))).congr
    filter_upwards [hfx, hgy] with z hx hy
    exact congrArg₂ (· * ·) hx hy
  -- The Hilbert product is the integral of the literal representatives.
  have hid : inner ℝ (frozenPathTest s T f hf hfc X)
      (frozenPathTest s T g hg hgc Y) = ∫ q, F q * G q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with q hqF hqG
    simp only [frozenPathTest, RCLike.inner_apply, conj_trivial, hqF, hqG, F, G, mul_comm]
  rw [Measure.volume_eq_prod] at hi
  -- Integrate first in space, then reverse the time coordinate.
  have hsection (r : ℝ) : (∫ z, F (r, z) * G (r, z)) =
      (Ioo s (s + T)).indicator (fun r => ∫ z,
        f (X.IccExtend T.2 (s + T - r) - z) *
        g (Y.IccExtend T.2 (s + T - r) - z)) r := by
    by_cases hr : r ∈ Ioo s (s + T)
    · rw [indicator_of_mem hr]
      apply integral_congr_ae
      filter_upwards with z
      have hp : (r, z) ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ z⟩
      simp only [F, G, frozenPathFunction, indicator_of_mem hp]
    · rw [indicator_of_notMem hr]
      have hz (z : ℝ) : F (r, z) * G (r, z) = 0 := by
        have hp : (r, z) ∉ Ioo s (s + T) ×ˢ (univ : Set ℝ) := fun h => hr h.1
        simp only [F, G, frozenPathFunction, indicator_of_notMem hp, zero_mul]
      simp_rw [hz, integral_zero]
  let H : ℝ → ℝ := fun v => ∫ z,
    f (X.IccExtend T.2 v - z) * g (Y.IccExtend T.2 v - z)
  -- Fubini gives time integrability; reflection puts it on the path interval.
  have htime : IntervalIntegrable (fun r => H (s + T - r)) volume s (s + T) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (le_add_of_nonneg_right (NNReal.coe_nonneg T))).mpr
    apply (integrable_indicator_iff measurableSet_Ioo).mp
    simpa only [hsection] using hi.integral_prod_left
  have htime' : IntervalIntegrable H volume 0 T := by
    have hh := (htime.comp_sub_left (s + T)).symm
    simpa only [sub_self, add_sub_cancel_left, sub_sub_cancel] using hh
  refine ⟨hspace, htime', ?_⟩
  rw [hid, Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [hsection]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo]
  change (∫ r in Ioc s (s + (T : ℝ)), H (s + (T : ℝ) - r)) = ∫ v in 0..(T : ℝ), H v
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right (NNReal.coe_nonneg T)),
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self, add_sub_cancel_left]

/-- Frozen-path covariance and differentiated covariance, with the orientation
`Y-X`; [BI-3.1], as used in [BI-5.2]. Self-contraction is zero. -/
theorem pathKernel_contractions_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => φ.covariance ε (Y.IccExtend T.2 v - X.IccExtend T.2 v))
      volume 0 T ∧
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (Y.IccExtend T.2 v - X.IccExtend T.2 v)) volume 0 T ∧
    inner ℝ (pathKernel φ ε s T X) (pathKernel φ ε s T Y) =
      ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε (Y.IccExtend T.2 v - X.IccExtend T.2 v) ∧
    inner ℝ (pathKernelDerivative φ ε s T X) (pathKernel φ ε s T Y) =
      -(∫ v in (0 : ℝ)..(T : ℝ), deriv (φ.covariance ε)
        (Y.IccExtend T.2 v - X.IccExtend T.2 v)) ∧
    ‖pathKernel φ ε s T X‖ ^ 2 = (T : ℝ) * φ.covariance ε 0 ∧
    inner ℝ (pathKernelDerivative φ ε s T X) (pathKernel φ ε s T X) = 0 := by
  have hc := (φ.covariance_properties_provider ε).1
  have hd := hc.continuous_deriv (by simp)
  have hdiff : Continuous (fun v => Y.IccExtend T.2 v - X.IccExtend T.2 v) :=
    (Y.IccExtend T.2).continuous.sub (X.IccExtend T.2).continuous
  have hcov (A B : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      inner ℝ (pathKernel φ ε s T A) (pathKernel φ ε s T B) =
        ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε (B.IccExtend T.2 v - A.IccExtend T.2 v) := by
    rw [pathKernel, pathKernel, (inner_frozenPathTest s T _ _ _ _ _ _ A B).2.2]
    apply intervalIntegral.integral_congr
    intro v _
    exact (φ.slope_contraction_provider ε _ _).2.1
  have hder (A B : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      inner ℝ (pathKernelDerivative φ ε s T A) (pathKernel φ ε s T B) =
        -(∫ v in (0 : ℝ)..(T : ℝ), deriv (φ.covariance ε)
          (B.IccExtend T.2 v - A.IccExtend T.2 v)) := by
    rw [pathKernelDerivative, pathKernel, (inner_frozenPathTest s T _ _ _ _ _ _ A B).2.2,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v _
    exact (φ.slope_derivative_contraction_provider ε _ _).2
  refine ⟨(hc.continuous.comp hdiff).intervalIntegrable 0 T,
    (hd.comp hdiff).intervalIntegrable 0 T, hcov X Y, hder X Y, ?_, ?_⟩
  · -- A single path has constant variance along the time band.
    rw [← real_inner_self_eq_norm_sq, hcov X X]
    simp only [sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · -- Oddness of the covariance derivative kills the diagonal contraction.
    rw [hder X X]
    simp only [sub_self, (φ.covariancePrimitive_properties_provider ε).2.2.2.2.2.2,
      intervalIntegral.integral_zero, neg_zero]

/-- Translation of a frozen path differentiates `k_X` to `k'_X` in `L²`;
[BI-3.1]. -/
theorem hasDerivAt_pathKernel_translate_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (a : ℝ) :
    HasDerivAt (fun b => pathKernel φ ε s T (X + ContinuousMap.const _ b))
      (pathKernelDerivative φ ε s T (X + ContinuousMap.const _ a)) a := by
  -- Specialize the shared compact-support Taylor argument to the mollifier.
  exact hasDerivAt_frozenPathTest_translate s T (φ.rescale ε)
    (φ.rescale_properties_provider ε).1 (rescale_hasCompactSupport_provider φ ε) X a

/-- The uniform-path estimates in [BI-3.1], including the second spatial
derivative for continuity of `k'_X`. Both spatial squared integrands are integrable. -/
theorem pathKernel_continuity_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) :
    Integrable (fun z => deriv (φ.rescale ε) z ^ 2) ∧
    Integrable (fun z => deriv (deriv (φ.rescale ε)) z ^ 2) ∧
    Continuous (pathKernel φ ε s T) ∧ Continuous (pathKernelDerivative φ ε s T) ∧
    ∀ X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ),
      ‖pathKernel φ ε s T X - pathKernel φ ε s T Y‖ ≤
        Real.sqrt T * Real.sqrt (∫ z, deriv (φ.rescale ε) z ^ 2) * ‖X - Y‖ ∧
      ‖pathKernelDerivative φ ε s T X - pathKernelDerivative φ ε s T Y‖ ≤
        Real.sqrt T * Real.sqrt (∫ z, deriv (deriv (φ.rescale ε)) z ^ 2) * ‖X - Y‖ := by
  have hf := (φ.rescale_properties_provider ε).1
  have hc := rescale_hasCompactSupport_provider φ ε
  have hdf : ContDiff ℝ ∞ (deriv (φ.rescale ε)) := (contDiff_infty_iff_deriv.mp hf).2
  have hi : Integrable (fun z => deriv (φ.rescale ε) z ^ 2) :=
    (hdf.continuous.memLp_of_hasCompactSupport hc.deriv (p := 2)).integrable_sq
  have hii : Integrable (fun z => deriv (deriv (φ.rescale ε)) z ^ 2) :=
    ((hdf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv.deriv (p := 2)).integrable_sq
  have hbound (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    norm_sub_timeBand_test_le s T (φ.rescale ε) hf hc X Y _ _
      (frozenPathFunction_memLp_provider s T (φ.rescale ε) hf.continuous hc X).coeFn_toLp
      (frozenPathFunction_memLp_provider s T (φ.rescale ε) hf.continuous hc Y).coeFn_toLp
  have hbound' (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    norm_sub_timeBand_test_le s T (deriv (φ.rescale ε)) hdf hc.deriv X Y _ _
      (frozenPathFunction_memLp_provider s T (deriv (φ.rescale ε)) hdf.continuous hc.deriv X).coeFn_toLp
      (frozenPathFunction_memLp_provider s T (deriv (φ.rescale ε)) hdf.continuous hc.deriv Y).coeFn_toLp
  have hl : LipschitzWith ⟨Real.sqrt T * Real.sqrt (∫ z, deriv (φ.rescale ε) z ^ 2),
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩ (pathKernel φ ε s T) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [dist_eq_norm]
    change ‖pathKernel φ ε s T X - pathKernel φ ε s T Y‖ ≤
      (Real.sqrt T * Real.sqrt (∫ z, deriv (φ.rescale ε) z ^ 2)) * ‖X - Y‖
    exact (hbound X Y).2
  have hl' : LipschitzWith ⟨Real.sqrt T * Real.sqrt (∫ z, deriv (deriv (φ.rescale ε)) z ^ 2),
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩ (pathKernelDerivative φ ε s T) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [dist_eq_norm]
    change ‖pathKernelDerivative φ ε s T X - pathKernelDerivative φ ε s T Y‖ ≤
      (Real.sqrt T * Real.sqrt (∫ z, deriv (deriv (φ.rescale ε)) z ^ 2)) * ‖X - Y‖
    exact (hbound' X Y).2
  exact ⟨hi, hii, hl.continuous, hl'.continuous, fun X Y => ⟨(hbound X Y).2, (hbound' X Y).2⟩⟩

end

/-- Finite sums of path pairings are linear on the parameter-environment
product and with the environment first, by the accepted A3 product-Fubini
theorem; [BI-3.1]. This is the version needed for suffix swaps and replicas. -/
theorem path_pairing_sum_eq_ae_provider {Ω ι A : Type*} [MeasurableSpace Ω] [Encodable ι]
    [MeasurableSpace A] (P : Measure Ω) (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (μ : Measure A) [SFinite μ] (n : ℕ)
    (X : A → Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX : ∀ i, Measurable (fun a => X a i)) :
    (∀ᵐ z ∂μ.prod P,
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (∑ i, pathKernel φ ε s T (X z.1 i)) z.2 =
        ∑ i, GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernel φ ε s T (X z.1 i)) z.2) ∧
    (∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (∑ i, pathKernel φ ε s T (X a i)) ω =
        ∑ i, GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernel φ ε s T (X a i)) ω) := by
  -- Apply finite Gaussian linearity on the path-environment product.
  have hk := (pathKernel_continuity_provider φ ε s T).2.2.1
  have hh := GaussianAnalysis.basisSeriesRepresentative_sum_comp_ae_provider μ P b S.W
    S.white_noise n (fun _ _ => (1 : ℝ)) (fun a i => pathKernel φ ε s T (X a i))
    (fun _ => measurable_const) (fun i => hk.measurable.comp (hX i))
  simpa only [one_smul, one_mul] using hh

/-- The Wick and full path weights are jointly measurable and positive.
The two noise pairings are also jointly measurable. The Wick subtraction is
`T Rε(0)/2` for this individual path; [BI-3.1]. Completeness is the standing
assumption in [BI-2.1] that makes the continuous Brownian path measurable. -/
theorem pathWeight_joint_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) :
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T z.1) z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T z.1) z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWickWeight b S.W φ ε s T z.1 z.2) ∧
    Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T z.1 z.2) ∧
    ∀ (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω),
      0 < pathWickWeight b S.W φ ε s T X ω ∧ 0 < pathWeight S b φ ε s T X ω ∧
      pathWickWeight b S.W φ ε s T X ω = Real.exp
        (GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernel φ ε s T X) ω -
          (T : ℝ) * φ.covariance ε 0 / 2) := by
  -- Compose the continuous Hilbert tests with the joint Gaussian representative.
  have hk := pathKernel_continuity_provider φ ε s T
  have hm := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b S.W
    (fun i => S.white_noise.1 (b i))
  have hpair := hm.comp ((hk.2.2.1.measurable.comp measurable_fst).prodMk measurable_snd)
  have hpair' := hm.comp ((hk.2.2.2.1.measurable.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => pathWickWeight b S.W φ ε s T z.1 z.2) :=
    (hpair.sub (((hk.2.2.1.norm.pow 2).measurable.comp measurable_fst).div_const 2)).exp
  -- The matched initial convolution is measurable jointly with the terminal endpoint.
  have hBm : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have hheight : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      mollifiedHeight φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)) :=
    (mollifiedHeight_joint_measurable φ ε).comp ((hBm.comp measurable_snd).prodMk
      ((ContinuousMap.measurable_eval (⟨T, T.2, le_rfl⟩ : Icc (0 : ℝ) (T : ℝ))).comp measurable_fst))
  refine ⟨hpair, hpair', hw, hw.mul hheight.exp, ?_⟩
  intro X ω
  refine ⟨Real.exp_pos _, mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  unfold pathWickWeight GaussianAnalysis.wickExp
  rw [(pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1]

/-- On the exact positive finite partition domain, `L` is integrable, its
real integral is `Zε`, and its normalized density defines a probability;
[BI-3.1]. Positivity of this domain almost surely is a K3 conclusion. -/
theorem polymerLaw_probability_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) :
    Integrable (fun X => pathWeight S b φ ε s T X ω.1) (referencePathLaw ν T x) ∧
    (∫ X, pathWeight S b φ ε s T X ω.1 ∂referencePathLaw ν T x) =
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal ∧
    IsProbabilityMeasure (polymerLaw S b φ ε s T ν x ω) := by
  have hk := (pathKernel_continuity_provider φ ε s T).2.2.1
  have hm := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b S.W
    (fun i => S.white_noise.1 (b i))
  have hp := hm.comp (hk.measurable.prodMk (measurable_const (a := ω.1)))
  have hw : Measurable (fun X => pathWickWeight b S.W φ ε s T X ω.1) :=
    (hp.sub ((hk.norm.pow 2).measurable.div_const 2)).exp
  have hh : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      mollifiedHeight φ ε (S.B ω.1) (X ⟨T, T.2, le_rfl⟩)) :=
    (mollifiedHeight_smooth_provider φ ε (S.B ω.1)).2.1.continuous.measurable.comp
      (ContinuousMap.measurable_eval (⟨T, T.2, le_rfl⟩ : Icc (0 : ℝ) (T : ℝ)))
  have hf : Measurable (fun X => pathWeight S b φ ε s T X ω.1) := hw.mul hh.exp
  have hn : ∀ X, 0 ≤ pathWeight S b φ ε s T X ω.1 :=
    fun _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  -- Finiteness of the positive partition gives ordinary integrability.
  have hi : Integrable (fun X => pathWeight S b φ ε s T X ω.1) (referencePathLaw ν T x) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hn)).mp ω.2.2.ne
  refine ⟨hi, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    hf.aestronglyMeasurable, ⟨?_⟩⟩
  -- Divide the nonnegative density by exactly its positive finite mass.
  rw [polymerLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hf.ennreal_ofReal]
  exact ENNReal.mul_inv_cancel ω.2.1.ne' ω.2.2.ne

private theorem mollifiedHeight_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    (fun ω => mollifiedHeight φ ε (S.B ω) y) =ᵐ[P] (ζ (φ.intervalTest ε y) : Ω → ℝ) := by
  have := S.white_noise.2.1.isProbabilityMeasure
  have hBm := S.brownian.aemeasurable_and_zero_provider.1
  let B := hBm.mk S.B
  have hB : Measurable B := hBm.measurable_mk
  have hBeq : S.B =ᵐ[P] B := hBm.ae_eq_mk
  let J := fun v => φ.rescale ε v • (GaussianAnalysis.orientedIntervalTest (y-v) -
    GaussianAnalysis.orientedIntervalTest (-v))
  -- Average the original Brownian interval increments in the spatial Hilbert space.
  have hi : Integrable J := (integral_orientedIntervalTest φ ε y).1
  let H : ℝ × Ω → ℝ := fun q => φ.rescale ε q.1 * (B q.2 (y-q.1) - B q.2 (-q.1))
  have hm : Measurable H := ((φ.rescale_properties_provider ε).1.continuous.measurable.comp measurable_fst).mul
    (((continuous_eval.measurable.comp ((hB.comp measurable_snd).prodMk
      (measurable_const.sub measurable_fst)))).sub
      (continuous_eval.measurable.comp ((hB.comp measurable_snd).prodMk measurable_fst.neg)))
  have hr (v : ℝ) : (ζ (J v) : Ω → ℝ) =ᵐ[P] fun ω => H (v,ω) := by
    dsimp only [J]
    rw [map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul (φ.rescale ε v)
      (ζ (GaussianAnalysis.orientedIntervalTest (y-v)) - ζ (GaussianAnalysis.orientedIntervalTest (-v))),
      Lp.coeFn_sub (ζ (GaussianAnalysis.orientedIntervalTest (y-v))) (ζ (GaussianAnalysis.orientedIntervalTest (-v))),
      hζ (y-v), hζ (-v), hBeq] with ω h1 h2 h3 h4 h5
    simp only [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, h5, smul_eq_mul, H]
  -- The linear isometry commutes with the average; Fubini identifies its sections.
  have hmap := ζ.toContinuousLinearMap.integral_comp_comm hi
  have he := GaussianAnalysis.integral_l2_coeFn volume P (fun v => ζ (J v)) H
    (ζ.toContinuousLinearMap.integrable_comp hi) hm.stronglyMeasurable hr
  have hj : (∫ v, J v) = φ.intervalTest ε y := (integral_orientedIntervalTest φ ε y).2
  rw [hj] at hmap
  change (∫ v, ζ (J v)) = ζ (φ.intervalTest ε y) at hmap
  rw [hmap] at he
  filter_upwards [he, hBeq] with ω hω hBω
  exact (congrArg (fun C => mollifiedHeight φ ε C y) hBω).trans hω.2.symm

/-- The smooth versions agree separately at each point with the isonormal
tests `j_(y,ε)` and `φε(y-·)`; [BI-3.1]. The input is precisely the standing
Brownian interval realization of [BI-2.1], supplied by K1. -/
theorem mollified_initial_realization_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    (fun ω => mollifiedHeight φ ε (S.B ω) y) =ᵐ[P]
      (ζ (φ.intervalTest ε y) : Ω → ℝ) ∧
    (fun ω => mollifiedSlope φ ε (S.B ω) y) =ᵐ[P]
      (ζ (φ.slopeTest ε y) : Ω → ℝ) := by
  -- First identify the pinned convolution, then differentiate its L² realization.
  have hh := mollifiedHeight_realization P S ζ hζ φ ε
  refine ⟨hh y, ?_⟩
  apply ae_derivative_of_L2_derivative P (fun x => ζ (φ.intervalTest ε x))
    (fun x ω => mollifiedHeight φ ε (S.B ω) x)
    (fun ω => mollifiedSlope φ ε (S.B ω) y) y (ζ (φ.slopeTest ε y))
    (fun x => (hh x).symm)
  · exact ζ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      ((φ.intervalTest_properties_provider ε).2.1 y)
  · intro ω
    exact (mollifiedHeight_smooth_provider φ ε (S.B ω)).2.2.2 y

/-- The initial exponential moments used in the path integrals of [BI-3.1];
the variance bound is the accepted mollified-interval contraction. -/
theorem mollifiedHeight_exponential_moment_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (p y : ℝ) :
    Integrable (fun ω => Real.exp (p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    (∫ ω, Real.exp (p * mollifiedHeight φ ε (S.B ω) y) ∂P) =
      Real.exp (p ^ 2 * ‖φ.intervalTest ε y‖ ^ 2 / 2) ∧
    (∫ ω, Real.exp (p * mollifiedHeight φ ε (S.B ω) y) ∂P) ≤
      Real.exp (p ^ 2 * |y| / 2) := by
  obtain ⟨ζ, hζ, _⟩ := GaussianAnalysis.exists_brownian_interval_linearIsometry_provider P S.B
    S.brownian.1 S.brownian.2.1 S.brownian.2.2
  have hh := mollifiedHeight_realization P S ζ hζ.2.1 φ ε y
  -- The Gaussian exponential formula gives the exact moment before contraction.
  have hg := GaussianAnalysis.integral_exp_sum_isonormal_provider P
    (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 1 (fun _ => p) (fun _ => φ.intervalTest ε y)
  have heq : (fun ω => Real.exp (p * mollifiedHeight φ ε (S.B ω) y)) =ᵐ[P]
      fun ω => Real.exp (p * (ζ (φ.intervalTest ε y) : Ω → ℝ) ω) :=
    hh.fun_comp (fun x => Real.exp (p * x))
  have hm : Integrable (fun ω => Real.exp (p * (ζ (φ.intervalTest ε y) : Ω → ℝ) ω)) P ∧
      (∫ ω, Real.exp (p * (ζ (φ.intervalTest ε y) : Ω → ℝ) ω) ∂P) =
        Real.exp (p ^ 2 * ‖φ.intervalTest ε y‖ ^ 2 / 2) := by
    simpa only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hg
  -- Convolution contraction bounds the variance by the oriented interval length.
  have hv := (φ.intervalTest_properties_provider ε).2.2.1 y
  refine ⟨hm.1.congr heq.symm, (integral_congr_ae heq).trans hm.2, ?_⟩
  rw [integral_congr_ae heq, hm.2]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (sq_nonneg p)) (by norm_num))

end KPZInvariance

end
