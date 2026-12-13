module

public import KPZInvariance.FourPath.DriftHeat
public import PathLaws.Brownian.HeatConvolution
public import PathLaws.Brownian.KilledHalfLine
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Spatial calculus and pair heat convolution, [BI-4.6] -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution
attribute [local instance] Measure.Subtype.measureSpace

namespace KPZInvariance.DriftUniformAux

/-- A bounded continuously differentiable function can be differentiated
under a finite translated integral; the bounded-potential case of [BI-4.6]. -/
theorem bounded_integral_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasure ν] (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (K : ℝ) (hb : ∀ y, ‖f y‖ ≤ K ∧ ‖fderiv ℝ f y‖ ≤ K) (x : E) :
    Integrable (fun z => f (x + z)) ν ∧
    Integrable (fun z => fderiv ℝ f (x + z)) ν ∧
    HasFDerivAt (fun y => ∫ z, f (y + z) ∂ν)
      (∫ z, fderiv ℝ f (x + z) ∂ν) x := by
  have hc := hf.continuous
  have hdc := hf.continuous_fderiv one_ne_zero
  have hi (y : E) : Integrable (fun z => f (y + z)) ν :=
    (integrable_const K).mono' (by fun_prop) (ae_of_all _ fun z => (hb _).1)
  have hdi : Integrable (fun z => fderiv ℝ f (x + z)) ν :=
    (integrable_const K).mono' (by fun_prop) (ae_of_all _ fun z => (hb _).2)
  refine ⟨hi x, hdi, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => f (y + z)) (F' := fun y z => fderiv ℝ f (y + z))
    (s := univ) (Filter.univ_mem)
    (Filter.Eventually.of_forall fun y => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (hi x) (hdc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z y _ => (hb _).2) (integrable_const K)
  exact ae_of_all _ fun z y _ => by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      (hf.differentiable one_ne_zero (y + z)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const z)

/-- Coordinate bounds control a directional derivative with the exact
coordinate sum used in the segment estimate of [BI-4.6]. -/
theorem partials_apply_le (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (B : ℝ)
    (hL : ∀ i, |L (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤ B)
    (u : EuclideanSpace ℝ (Fin 4)) :
    |L u| ≤ B * ∑ i : Fin 4, |u i| := by
  have he : L u = ∑ i : Fin 4, u i * L (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
  rw [he, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hL i) (abs_nonneg _)

/-- The weighted coordinate bound gives the segment estimate in [BI-4.6]. -/
theorem weighted_segment_bound (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hf : Differentiable ℝ f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x i, |fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
      M * Real.exp (2 * ∑ j : Fin 4, |x j|))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    |f y - f x| ≤ M * Real.exp (2 * ∑ j : Fin 4, |x j|) *
      (∑ j : Fin 4, |y j - x j|) * Real.exp (2 * ∑ j : Fin 4, |y j - x j|) := by
  let d := y - x
  let B := M * Real.exp (2 * ∑ j : Fin 4, |x j|) *
    Real.exp (2 * ∑ j : Fin 4, |d j|)
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • d))
      (fderiv ℝ f (x + t • d) d) t := by
    convert! (hf _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add x) using 1
    simp only [one_smul, id_eq]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (x + t • d) d‖ ≤ B * ∑ j : Fin 4, |d j| := by
    have hs : (∑ j : Fin 4, |(x + t • d) j|) ≤
        (∑ j : Fin 4, |x j|) + ∑ j : Fin 4, |d j| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      calc
        |(x + t • d) j| ≤ |x j| + |t * d j| := abs_add_le _ _
        _ ≤ |x j| + |d j| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht.2) _
    have hE : M * Real.exp (2 * ∑ j : Fin 4, |(x + t • d) j|) ≤ B := by
      dsimp only [B]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs])) hM
    rw [Real.norm_eq_abs]
    exact (partials_apply_le _ _ (hb _) d).trans
      (mul_le_mul_of_nonneg_right hE (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel, Real.norm_eq_abs,
    B, d, PiLp.sub_apply, mul_assoc, mul_left_comm, mul_comm] using h

/-- The scalar pair heat convolution has the kernel derivative used in
the short-time subtraction of [BI-4.6]. -/
theorem covariance_heat_hasDerivAt (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (v : Ioi (0 : ℝ)) (d : ℝ) :
    Integrable (fun z : ℝ => φ.covariance ε z * gaussianPDFReal 0 (2 * v.1.toNNReal) (d - z)) ∧
    Integrable (fun z : ℝ => φ.covariance ε z * deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) (d - z)) ∧
    HasDerivAt
      (fun a : ℝ => ∫ z : ℝ, φ.covariance ε z *
        gaussianPDFReal 0 (2 * v.1.toNNReal) (a - z))
      (∫ z : ℝ, φ.covariance ε z *
        deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) (d - z)) d := by
  have hR := φ.covariance_properties_provider ε
  have hmeas (a : ℝ) : Measurable (fun z : ℝ => φ.covariance ε z *
      gaussianPDFReal 0 (2 * v.1.toNNReal) (a - z)) :=
    hR.1.continuous.measurable.mul
      ((measurable_gaussianPDFReal _ _).comp (measurable_const.sub measurable_id))
  have hp : Integrable (fun z : ℝ => gaussianPDFReal 0 (2 * v.1.toNNReal) (d - z)) :=
    (integrable_gaussianPDFReal 0 (2 * v.1.toNNReal)).comp_sub_left d
  have hval : Integrable (fun z : ℝ => φ.covariance ε z *
      gaussianPDFReal 0 (2 * v.1.toNNReal) (d - z)) := by
    apply (hp.const_mul (φ.covariance ε 0)).mono' (hmeas d).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR.2.2.1 z),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right ((φ.covariance_estimates_provider ε).1 z).1
        (gaussianPDFReal_nonneg _ _ _)
  obtain ⟨K, hK⟩ := PathLaws.exists_bound_deriv_gaussianPDFReal_varianceTwo v
  have hdc : Measurable (fun a : ℝ => deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) a) := by
    have heq : (fun a : ℝ => deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) a) =
        (fun a : ℝ => -a / (2 * v.1) * gaussianPDFReal 0 (2 * v.1.toNNReal) a) :=
      funext fun a => (PathLaws.hasDerivAt_gaussianPDFReal_varianceTwo_provider v a).deriv
    rw [heq]
    fun_prop
  -- Differentiate under the integral using the bounded Gaussian derivative.
  refine ⟨hval, hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a z : ℝ => φ.covariance ε z * gaussianPDFReal 0 (2 * v.1.toNNReal) (a - z))
    (F' := fun a z : ℝ => φ.covariance ε z *
      deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) (a - z))
    (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hmeas a).aestronglyMeasurable) hval
    ((hR.1.continuous.measurable).mul (hdc.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z a _ => ?_) (hR.2.2.2.2.1.norm.mul_const K)
    (ae_of_all _ fun z a _ => ?_)⟩
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  · have hg := (PathLaws.hasDerivAt_gaussianPDFReal_varianceTwo_provider v (a - z)).differentiableAt.hasDerivAt
    have hd := hg.comp a
      ((hasDerivAt_id a).sub_const z)
    convert! hd.const_mul (φ.covariance ε z) using 1
    simp only [mul_one]

/-- A Gaussian pair in the potential reduces to its scalar variance-two
heat convolution; this is the difference-direction calculation in [BI-4.6]. -/
theorem pair_heat_eq (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (v : Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) (hij : i ≠ j) :
    Integrable (fun z : Fin 4 → ℝ =>
      φ.covariance ε ((x i - x j) + (z i - z j)))
        (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v.1, v.2.le⟩)) ∧
    Integrable (fun a : ℝ => φ.covariance ε a *
      gaussianPDFReal 0 (2 * v.1.toNNReal) ((x i - x j) - a)) ∧
    (∫ z : Fin 4 → ℝ, φ.covariance ε ((x i - x j) + (z i - z j))
      ∂Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v.1, v.2.le⟩)) =
      ∫ a : ℝ, φ.covariance ε a *
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((x i - x j) - a) := by
  let σ : ℝ≥0 := ⟨v.1, v.2.le⟩
  let ν := fun _ : Fin 4 => gaussianReal 0 σ
  have hR := φ.covariance_properties_provider ε
  have hi := (DriftHeatAux.pair_gaussian_bound φ ε v.1 v.2 (x i - x j) i j hij).1
  refine ⟨hi, (covariance_heat_hasDerivAt φ ε v (x i - x j)).1, ?_⟩
  -- The coordinate difference has twice the single-coordinate variance.
  have hlaw := DriftHeatAux.gaussian_difference_law σ j i hij.symm
  -- Transfer the scalar Gaussian law to its heat-density integral.
  have hcomp := hlaw.integral_comp (f := fun a : ℝ => φ.covariance ε ((x i - x j) - a))
    ((hR.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have heq : (∫ z : Fin 4 → ℝ, φ.covariance ε ((x i - x j) + (z i - z j))
      ∂Measure.pi ν) = ∫ a : ℝ, φ.covariance ε ((x i - x j) - a)
        ∂gaussianReal 0 (2 * σ) := by
    convert! hcomp using 1
    congr 1
    funext z
    congr 1
    ring
  rw [heq, integral_gaussianReal_eq_integral_smul (by
    apply mul_ne_zero (by norm_num)
    exact NNReal.coe_ne_zero.mp v.2.ne')]
  have ht : v.1.toNNReal = σ := by
    apply NNReal.coe_injective
    exact Real.coe_toNNReal _ v.2.le
  rw [ht]
  rw [← integral_sub_left_eq_self
    (fun a : ℝ => φ.covariance ε a * gaussianPDFReal 0 (2 * σ) ((x i - x j) - a))
    volume (x i - x j)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    simp only [sub_sub_cancel, smul_eq_mul, mul_comm]

/-- Gaussian integrability implies integrability of its density formula,
with the same integral, as needed in [BI-4.6]. -/
theorem density_integrable_of_gaussian (v : ℝ) (hv : 0 < v)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) (hf : Continuous f)
    (hi : Integrable f (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) :
    Integrable (fun z : Fin 4 → ℝ =>
      GaussianAnalysis.productGaussianDensity v hv z * f (WithLp.toLp 2 z)) ∧
    (∫ z, f z ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv z * f (WithLp.toLp 2 z) := by
  have hLp : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩))
      (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, PathLaws.VectorFiltrationAux.map_gaussian_pi ⟨v, hv.le⟩⟩
  have hpi := hLp.integrable_comp_of_integrable hi
  rw [DriftHeatAux.gaussian_pi_density 4 v hv] at hpi
  have hd : Measurable (fun z : Fin 4 → ℝ =>
      ENNReal.ofReal (GaussianAnalysis.productGaussianDensity v hv z)) := by
    unfold GaussianAnalysis.productGaussianDensity
    fun_prop
  have hb := (integrable_withDensity_iff_integrable_smul' hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hpi
  have hn (z : Fin 4 → ℝ) : 0 ≤ GaussianAnalysis.productGaussianDensity v hv z :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] at hb
  exact ⟨hb, (DriftHeatAux.gaussian_integral_density v hv f hf hb).2⟩

/-- Centered product heat densities are even; this tracks the displacement
sign in [BI-4.6]. -/
theorem density_neg (v : ℝ) (hv : 0 < v) (z : Fin 4 → ℝ) :
    GaussianAnalysis.productGaussianDensity v hv (-z) =
      GaussianAnalysis.productGaussianDensity v hv z := by
  apply Finset.prod_congr rfl
  intro j _
  unfold gaussianPDFReal
  simp only [Pi.neg_apply, sub_zero, neg_sq]

/-- The bounded smooth potential has a differentiable heat convolution and
the literal signed-kernel coordinate derivative in [BI-4.6]. -/
theorem potential_heat_regular (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (v : Ioi (0 : ℝ)) :
    (∀ x, Integrable (fun z => fourPathPotential φ ε (x + z))
      (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4),
      Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensity v.1 v.2 z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      (∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v.1 v.2 z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)) =
        ∫ z, fourPathPotential φ ε (x + z)
          ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    Differentiable ℝ (fun x => ∫ z, fourPathPotential φ ε (x + z)
      ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z)
        ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
          fourPathPotential φ ε (x - WithLp.toLp 2 z) := by
  rcases v with ⟨v, hv⟩
  change 0 < v at hv
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
    (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))
  obtain ⟨K, hK⟩ := fourPath_fixed_scale_bounds_provider φ ε hε
  have hV : ContDiff ℝ 1 (fourPathPotential φ ε) :=
    (fourPathPotential_smooth_provider φ ε hε).of_le (by norm_num)
  -- Differentiate the bounded potential under the Gaussian expectation.
  have hreg (x : EuclideanSpace ℝ (Fin 4)) := bounded_integral_hasFDerivAt ν
    (fourPathPotential φ ε) hV K (fun y => ⟨(hK y).1, (hK y).2.1⟩) x
  have hplus (x : EuclideanSpace ℝ (Fin 4)) := density_integrable_of_gaussian v hv
    (fun z => fourPathPotential φ ε (x + z)) (by fun_prop) (hreg x).1
  -- Reflect the density to the source's spatial displacement convention.
  have hneg (x : EuclideanSpace ℝ (Fin 4)) (z : Fin 4 → ℝ) :
      GaussianAnalysis.productGaussianDensity v hv (-z) *
        fourPathPotential φ ε (x + WithLp.toLp 2 (-z)) =
      GaussianAnalysis.productGaussianDensity v hv z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z) := by
    rw [density_neg, WithLp.toLp_neg, ← sub_eq_add_neg]
  refine ⟨fun x => (hreg x).1, fun x => ⟨(hplus x).1.comp_neg.congr (ae_of_all _ (hneg x)), ?_⟩,
    fun x => (hreg x).2.2.differentiableAt, ?_⟩
  · change (∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)) =
      ∫ z, fourPathPotential φ ε (x + z) ∂ν
    calc
      _ = ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv (-z) *
          fourPathPotential φ ε (x + WithLp.toLp 2 (-z)) :=
        integral_congr_ae (ae_of_all _ fun z => (hneg x z).symm)
      _ = ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv z *
          fourPathPotential φ ε (x + WithLp.toLp 2 z) := by
        convert! integral_neg_eq_self
          (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensity v hv z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) volume using 1
      _ = _ := (hplus x).2.symm
  intro x i
  let e := EuclideanSpace.basisFun (Fin 4) ℝ i
  -- Differentiate the Gaussian kernel with the continuous-test heat calculus.
  have hk := PathLaws.HeatConvolution.hasDerivAt_integral ⟨v, hv.le⟩ hv
    (fourPathPotential φ ε) hV.continuous K 0
    K.2 le_rfl
    (fun y => by simpa only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs] using (hK y).1) x i
  have hxi := hk.2.1
  have hd := (hreg x).2.2.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
    (by simp only [id_eq, zero_smul, add_zero])
  have hscore : fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z) ∂ν) x e =
      ∫ z : EuclideanSpace ℝ (Fin 4), (z i / v) * fourPathPotential φ ε (x + z) ∂ν := by
    rw [(hreg x).2.2.fderiv]
    simp only [one_smul, Function.comp_def, id_eq, e, EuclideanSpace.basisFun_apply] at hd
    convert! hd.unique hk.2.2 using 1
    simp only [e, EuclideanSpace.basisFun_apply]
  have hraw := density_integrable_of_gaussian v hv
    (fun z => (z i / v) * fourPathPotential φ ε (x + z)) (by fun_prop) hxi
  have hsign (z : Fin 4 → ℝ) : GaussianAnalysis.productGaussianDensity v hv (-z) *
      (((WithLp.toLp 2 (-z)) i / v) * fourPathPotential φ ε (x + WithLp.toLp 2 (-z))) =
      GaussianAnalysis.productGaussianDensityDeriv v hv i z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z) := by
    rw [density_neg, WithLp.toLp_neg, ← sub_eq_add_neg]
    unfold GaussianAnalysis.productGaussianDensityDeriv
    simp only [PiLp.neg_apply]
    ring
  refine ⟨hraw.1.comp_neg.congr (ae_of_all _ hsign), ?_⟩
  rw [hscore, hraw.2, ← integral_neg_eq_self]
  exact integral_congr_ae (ae_of_all _ hsign)

/-- The four-dimensional heat average is the sum of the six scalar pair
convolutions, as used in the time-integrated derivative estimate of [BI-4.6]. -/
theorem potential_heat_pair_sum (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (v : Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    Integrable (fun z => fourPathPotential φ ε (x + z))
      (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    (∀ i j : Fin 4, Integrable (fun a : ℝ => φ.covariance ε a *
      gaussianPDFReal 0 (2 * v.1.toNNReal) ((x i - x j) - a))) ∧
    (∫ z, fourPathPotential φ ε (x + z)
      ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        ∫ a : ℝ, φ.covariance ε a *
          gaussianPDFReal 0 (2 * v.1.toNNReal) ((x i - x j) - a) := by
  classical
  have hc := (fourPathPotential_smooth_provider φ ε hε).continuous
  refine ⟨(potential_heat_regular φ ε hε v).1 x,
    fun i j => (covariance_heat_hasDerivAt φ ε v (x i - x j)).1, ?_⟩
  let ν := Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v.1, v.2.le⟩)
  have hLp : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ν
      (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, PathLaws.VectorFiltrationAux.map_gaussian_pi ⟨v.1, v.2.le⟩⟩
  have hfun : (fun z : Fin 4 → ℝ => fourPathPotential φ ε (x + WithLp.toLp 2 z)) =
      (fun z => ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        φ.covariance ε ((x i - x j) + (z i - z j))) := by
    funext z
    unfold fourPathPotential
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (φ.covariance ε)
    simp only [PiLp.add_apply]
    ring
  -- Split the heat average over the six coordinate pairs.
  have hpair (i j : Fin 4) (hij : i < j) := pair_heat_eq φ ε v x i j hij.ne
  rw [← hLp.hasLaw.integral_comp (f := fun z => fourPathPotential φ ε (x + z))
    (by fun_prop)]
  change (∫ z : Fin 4 → ℝ, fourPathPotential φ ε (x + WithLp.toLp 2 z) ∂ν) = _
  rw [hfun, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j hj => (hpair i j (Finset.mem_filter.mp hj).2).2.2
    · exact fun j hj => (hpair i j (Finset.mem_filter.mp hj).2).1
  · intro i _
    exact integrable_finsetSum _ fun j hj => (hpair i j (Finset.mem_filter.mp hj).2).1

/-- Each spatial partial is the corresponding signed sum of scalar pair
heat derivatives; [BI-4.6]. -/
theorem potential_heat_partial_pair_sum (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (v : Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    (∀ y, Integrable (fun z => fourPathPotential φ ε (y + z))
      (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
    (∀ i j : Fin 4, Integrable (fun a : ℝ => φ.covariance ε a *
      deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) ((x i - x j) - a))) ∧
    fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z)
      ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) x
        (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        (∫ a : ℝ, φ.covariance ε a *
          deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) ((x i - x j) - a)) *
            ((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0) := by
  classical
  refine ⟨(potential_heat_regular φ ε hε v).1,
    fun i j => (covariance_heat_hasDerivAt φ ε v (x i - x j)).2.1, ?_⟩
  let L := fun i j : Fin 4 => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j
  have hd (i j : Fin 4) := (covariance_heat_hasDerivAt φ ε v (x i - x j)).2.2.comp_hasFDerivAt
    x (L i j).hasFDerivAt
  have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j : Fin 4 => i < j)) fun j _ => hd i j
  simp only [Function.comp_apply, L, sub_apply, PiLp.proj_apply] at hh
  have he : (fun y => ∫ z, fourPathPotential φ ε (y + z)
      ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      (fun y : EuclideanSpace ℝ (Fin 4) =>
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
          ∫ a : ℝ, φ.covariance ε a * gaussianPDFReal 0 (2 * v.1.toNNReal) ((y i - y j) - a)) :=
    funext fun y => (potential_heat_pair_sum φ ε hε v y).2.2
  rw [he, hh.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    sub_apply, PiLp.proj_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]

/-- P8 bounds the absolute time integral of each signed pair derivative.
Summing the six pairs proves the potential estimate in [BI-4.6]. -/
theorem potential_heat_partial_time_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    (∀ (v : Ioi (0 : ℝ)) (y : EuclideanSpace ℝ (Fin 4)),
      Integrable (fun z => fourPathPotential φ ε (y + z))
        (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
    Integrable (fun v : Ioi (0 : ℝ) =>
      |fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z)
        ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) x
          (EuclideanSpace.basisFun (Fin 4) ℝ k)|) volume ∧
    (∫ v : Ioi (0 : ℝ),
      |fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z)
        ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) x
          (EuclideanSpace.basisFun (Fin 4) ℝ k)|) ≤ 3 := by
  classical
  refine ⟨fun v => (potential_heat_regular φ ε hε v).1, ?_⟩
  let b := fun (v : Ioi (0 : ℝ)) (i j : Fin 4) => ∫ a : ℝ, φ.covariance ε a *
    deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) ((x i - x j) - a)
  let c := fun i j : Fin 4 => (if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0
  have hc (i j : Fin 4) : |c i j| ≤ 1 := by dsimp only [c]; split_ifs <;> norm_num
  -- Apply the absolute time-integral bound separately to each pair.
  have hb (i j : Fin 4) : Integrable (fun v => b v i j) volume ∧
      (∫ v : Ioi (0 : ℝ), |b v i j|) ≤ 1 / 2 := by
    have hR := φ.covariance_properties_provider ε
    have ht := PathLaws.integral_abs_convolution_deriv_gaussianPDFReal_varianceTwo_le_provider
      (φ.covariance ε) hR.2.2.2.2.1 (ae_of_all _ hR.2.2.1) hR.2.2.2.2.2.1 (x i - x j)
    have habs : Integrable (fun v : Ioi (0 : ℝ) => |b v i j|) volume :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp ht.2.1
    have hm : Measurable (fun p : Ioi (0 : ℝ) × ℝ => φ.covariance ε p.2 *
        deriv (gaussianPDFReal 0 (2 * p.1.1.toNNReal)) ((x i - x j) - p.2)) :=
      (hR.1.continuous.measurable.comp measurable_snd).mul
        (PathLaws.measurable_deriv_gaussianPDFReal_varianceTwo.comp
          (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
    have hbm : AEStronglyMeasurable (fun v : Ioi (0 : ℝ) => b v i j) volume :=
      hm.aestronglyMeasurable.integral_prod_right'
    refine ⟨(integrable_norm_iff hbm).mp (by simpa only [Real.norm_eq_abs] using habs), ?_⟩
    change (∫ v : Ioi (0 : ℝ),
      |(φ.covariance ε ⋆ deriv (gaussianPDFReal 0 (2 * v.1.toNNReal))) (x i - x j)|) ≤ _
    rw [integral_subtype measurableSet_Ioi (fun v : ℝ =>
      |(φ.covariance ε ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) (x i - x j)|)]
    exact ht.2.2
  -- Sum the six half-unit bounds after taking the coordinate signs into account.
  have hi := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum (Finset.univ.filter (fun j : Fin 4 => i < j)) fun j _ =>
      (hb i j).1.mul_const (c i j)
  have hmajor := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum (Finset.univ.filter (fun j : Fin 4 => i < j)) fun j _ => (hb i j).1.abs
  have he (v : Ioi (0 : ℝ)) := (potential_heat_partial_pair_sum φ ε hε v x k).2.2
  have hji : Integrable (fun v : Ioi (0 : ℝ) =>
      fderiv ℝ (fun y => ∫ z, fourPathPotential φ ε (y + z)
        ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) x
          (EuclideanSpace.basisFun (Fin 4) ℝ k)) volume :=
    hi.congr (ae_of_all _ fun v => (he v).symm)
  refine ⟨hji.abs, ?_⟩
  calc
    _ ≤ ∫ v : Ioi (0 : ℝ), ∑ i : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), |b v i j| := by
      apply integral_mono hji.abs hmajor
      intro v
      dsimp only
      rw [he v]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc i j)
    _ = ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        ∫ v : Ioi (0 : ℝ), |b v i j| := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ fun j _ => (hb i j).1.abs
      · exact fun i _ => integrable_finsetSum _ fun j _ => (hb i j).1.abs
    _ ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hb i j).2
    _ = 3 := by
      simp_rw [Finset.sum_filter]
      norm_num [Fin.sum_univ_succ]

end KPZInvariance.DriftUniformAux
