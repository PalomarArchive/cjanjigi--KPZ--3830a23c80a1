module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import HermiteSobolev.Measure.AffineTransport

/-!
# Finite-dimensional Gaussian densities

The product standard-normal density, transported by the positive-definite covariance
square root, gives the Gaussian density used in `prop:mixing`. Gaussian laws are
identified by their mean and coordinate covariance, as needed in `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace MatrixOrder
open scoped Matrix.Norms.L2Operator

/-- A Gaussian process indexed by a finite type gives a Gaussian function vector
(`prop:mixing`, `sec:WNsetting`). -/
theorem ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_fintype
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} {Y : I → Ω → ℝ} (hY : IsGaussianProcess Y P) :
    HasGaussianLaw (fun ω i => Y i ω) P := by
  classical
  -- Reindex the Gaussian law on the full finite set by the original index type.
  exact (hY.hasGaussianLaw Finset.univ).map
    (ContinuousLinearMap.pi fun i : I =>
      ContinuousLinearMap.proj (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset I)))

/-- The covariance matrix of square-integrable real coordinates is positive
semidefinite (`prop:mixing`, `sec:WNsetting`). -/
theorem ProbabilityTheory.covariance_matrix_posSemidef
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : I → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) :
    (show Matrix I I ℝ from fun i j => covariance (Y i) (Y j) P).PosSemidef := by
  let b := (EuclideanSpace.basisFun I ℝ).toBasis
  -- The coordinate matrix represents the positive semidefinite covariance form.
  have hmatrix : LinearMap.toMatrix₂ b b
      (covarianceBilin (P.map (fun ω => WithLp.toLp 2 (fun i => Y i ω)))).toBilinForm =
      (fun i j => covariance (Y i) (Y j) P) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    exact covarianceBilin_apply_basisFun hY i j
  rw [← hmatrix]
  exact (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).mp
    (LinearMap.BilinForm.isPosSemidef_iff.mp isPosSemidef_covarianceBilin)

namespace HermiteSobolev

private theorem pi_gaussianReal_density {I : Type*} [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) =
      volume.withDensity (fun x : I → ℝ =>
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  -- On rectangles, Fubini factors the density integral into scalar Gaussian masses.
  apply Measure.pi_eq
  intro s hs
  have hi := Integrable.fintype_prod (fun _ : I => integrable_gaussianPDFReal 0 1)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  apply Finset.prod_congr rfl
  intro i _
  exact (gaussianReal_apply_eq_integral 0 (by norm_num) (s i)).symm

private theorem stdGaussian_density {I : Type*} [Fintype I] :
    stdGaussian (EuclideanSpace ℝ I) =
      volume.withDensity (fun z => ENNReal.ofReal
        (Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
          Real.exp (-(∑ i, z i ^ 2) / 2))) := by
  classical
  -- First move the product density to Euclidean coordinates.
  have htransport :
      (Measure.pi (fun _ : I => gaussianReal 0 1)).map (WithLp.toLp 2) =
        volume.withDensity (fun z : EuclideanSpace ℝ I =>
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) := by
    rw [pi_gaussianReal_density]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs,
      withDensity_apply _ ((by fun_prop : Measurable (WithLp.toLp 2)) hs),
      withDensity_apply _ hs]
    exact (PiLp.volume_preserving_toLp I).setLIntegral_comp_preimage hs
      (f := fun z : EuclideanSpace ℝ I =>
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) (by fun_prop)
  rw [map_pi_eq_stdGaussian] at htransport
  rw [htransport]
  congr 1
  funext z
  congr 1
  -- Combine the scalar exponentials and their common normalization.
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.card_univ,
    Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  congr 1
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- A positive-definite covariance matrix gives the normalized Lebesgue density
of its centered Gaussian law (`prop:mixing`). -/
theorem multivariateGaussian_density
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (hS : S.PosDef) :
    let p : EuclideanSpace ℝ I → ℝ := fun z =>
      Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
        (Real.sqrt S.det)⁻¹ *
        Real.exp (-(∑ i, ∑ j, z i * S⁻¹ i j * z j) / 2)
    Integrable p volume ∧
    (∀ z, 0 ≤ p z) ∧
    (∫ z, p z) = 1 ∧
    multivariateGaussian 0 S =
      volume.withDensity (fun z => ENNReal.ofReal (p z)) := by
  let p : EuclideanSpace ℝ I → ℝ := fun z =>
    Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
      (Real.sqrt S.det)⁻¹ *
      Real.exp (-(∑ i, ∑ j, z i * S⁻¹ i j * z j) / 2)
  change Integrable p volume ∧ (∀ z, 0 ≤ p z) ∧ (∫ z, p z) = 1 ∧
    multivariateGaussian 0 S = volume.withDensity (fun z => ENNReal.ofReal (p z))
  have hp : Measurable p := by fun_prop
  have hnonneg (z) : 0 ≤ p z := by dsimp [p]; positivity
  -- Positive definiteness makes the covariance square root invertible.
  let R := CFC.sqrt S
  have hdet : R.det = Real.sqrt S.det := by
    simpa only [R, RCLike.sqrt_real] using hS.posSemidef.det_sqrt
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (by
    rw [hdet]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne')
  let b := (EuclideanSpace.basisFun I ℝ).toBasis
  let A := (Matrix.toLinearEquiv b R hunit).toContinuousLinearEquiv
  have hAsymm (z) : A.symm z = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ z := rfl
  have hdetA : LinearMap.det A.toLinearEquiv.toLinearMap = Real.sqrt S.det := by
    change LinearMap.det (Matrix.toLin b b R) = _
    rw [LinearMap.det_toLin, hdet]
  -- The inverse square root turns the squared Euclidean norm into the inverse covariance form.
  have hquad (z : EuclideanSpace ℝ I) :
      ‖A.symm z‖ ^ 2 = ∑ i, ∑ j, z i * S⁻¹ i j * z j := by
    have hRinv : (R⁻¹).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).inv
    have hself : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹) :=
      hRinv.isHermitian.isSelfAdjoint.map _
    rw [← real_inner_self_eq_norm_sq, hAsymm, ← ContinuousLinearMap.adjoint_inner_right,
      IsSelfAdjoint.adjoint_eq hself, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, ← Matrix.mul_inv_rev,
      show R * R = S from CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg,
      Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  -- Affine Haar transport supplies the Jacobian; the preceding identities identify the formula.
  have hmap : multivariateGaussian 0 S =
      volume.withDensity (fun z => ENNReal.ofReal (p z)) := by
    have ht := MeasureTheory.Measure.map_affine_withDensity volume A (0 : EuclideanSpace ℝ I)
      (fun z => ENNReal.ofReal
        (Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
          Real.exp (-(∑ i, z i ^ 2) / 2))) (by fun_prop)
    rw [← stdGaussian_density] at ht
    simp only [add_zero, sub_zero] at ht
    rw [multivariateGaussian]
    simp only [zero_add]
    change (stdGaussian (EuclideanSpace ℝ I)).map A = _
    rw [ht]
    congr 1
    funext z
    rw [hdetA, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)),
      ← ENNReal.ofReal_mul (by positivity), ← EuclideanSpace.real_norm_sq_eq,
      hquad]
    congr 1
    dsimp only [p]
    ring
  -- Probability mass one gives integrability and the normalization of this nonnegative density.
  have : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (p z))) :=
    hmap ▸ inferInstance
  have hi : Integrable p volume := by
    have hconst : Integrable (fun _ : EuclideanSpace ℝ I => (1 : ℝ))
        (volume.withDensity (fun z => ENNReal.ofReal (p z))) := integrable_const 1
    have hw := (integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hconst
    simpa only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul, mul_one] using hw
  refine ⟨hi, hnonneg, ?_, hmap⟩
  have hmass := integral_withDensity_eq_integral_toReal_smul (μ := volume) hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))
  simpa only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul] using hmass.symm

/-- A centered finite Gaussian vector is determined by its coordinate covariance
(`prop:mixing`). -/
theorem _root_.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_of_integral_eq_zero
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I)
    (hX : HasGaussianLaw X P)
    (hmean : Integrable X P ∧ (∫ ω, X ω ∂P) = 0) :
    P.map X = multivariateGaussian 0
      (fun i j => covariance (fun ω => X ω i) (fun ω => X ω j) P) := by
  have := hX.isProbabilityMeasure
  have := hX.isGaussian_map
  let b := (EuclideanSpace.basisFun I ℝ).toBasis
  let S : Matrix I I ℝ := fun i j => covariance (fun ω => X ω i) (fun ω => X ω j) P
  -- The shared covariance result supplies positivity; retain its basiswise identity.
  have hS : S.PosSemidef :=
    covariance_matrix_posSemidef (fun i => (hX.map_fun (EuclideanSpace.proj i)).memLp_two)
  have hcoord (i j : I) : covarianceBilin (P.map X) (b i) (b j) = S i j := by
    exact covarianceBilin_apply_basisFun
      (fun i => (hX.map_fun (EuclideanSpace.proj i)).memLp_two) i j
  -- Equal means and equal covariance forms identify the two Gaussian laws.
  change P.map X = multivariateGaussian (0 : EuclideanSpace ℝ I) S
  have : IsGaussian (multivariateGaussian (0 : EuclideanSpace ℝ I) S) :=
    ProbabilityTheory.isGaussian_multivariateGaussian
  apply IsGaussian.ext
  · rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
    simpa only [id_eq, integral_id_multivariateGaussian] using hmean.2
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_basis b
    intro i j
    change covarianceBilin (P.map X) (b i) (b j) =
      covarianceBilin (multivariateGaussian 0 S) (b i) (b j)
    rw [hcoord, covarianceBilin_multivariateGaussian hS]
    simp [b]

end HermiteSobolev
