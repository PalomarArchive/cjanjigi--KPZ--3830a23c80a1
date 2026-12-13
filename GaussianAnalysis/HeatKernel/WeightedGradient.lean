module

public import GaussianAnalysis.Frozen.BI.A8WeightedGradient.ProductGaussianDensity
public import GaussianAnalysis.Frozen.BI.A8WeightedGradient.ProductGaussianDensityDeriv

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Pi
import GaussianAnalysis.HeatKernel.Derivatives
import Mathlib.Tactic

/-! Exponentially weighted product Gaussian bounds used in [BI-4.6]. -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped BigOperators

example {n : ℕ} (v : ℝ) (hv : 0 < v) (z : Fin n → ℝ) :
    productGaussianDensity v hv z =
      ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) := by
  rfl

example {n : ℕ} (v : ℝ) (hv : 0 < v)
    (i : Fin n) (z : Fin n → ℝ) :
    productGaussianDensityDeriv v hv i z =
      -(z i) / v * ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) := by
  rfl

/-- The explicit formula is the coordinate derivative of the product Gaussian
density, as used in [BI-4.6]. -/
theorem hasDerivAt_productGaussianDensity_update_provider {n : ℕ}
    (v : ℝ) (hv : 0 < v) (i : Fin n) (z : Fin n → ℝ) :
    HasDerivAt
      (fun a : ℝ =>
        productGaussianDensity v hv (Function.update z i a))
      (productGaussianDensityDeriv v hv i z) (z i) := by
  classical
  -- Separate the varying coordinate from the other density factors.
  have hprod (a : ℝ) :
      productGaussianDensity v hv (Function.update z i a) =
        gaussianPDFReal 0 ⟨v, hv.le⟩ a *
          ∏ j ∈ Finset.univ.erase i, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) := by
    unfold productGaussianDensity
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  -- Reuse the spatial Gaussian derivative in the varying coordinate.
  have hscalar : HasDerivAt (fun a : ℝ => gaussianPDFReal 0 ⟨v, hv.le⟩ a)
      (-z i / v * gaussianPDFReal 0 ⟨v, hv.le⟩ (z i)) (z i) := by
    simpa only [sub_zero, NNReal.mk] using hasDerivAt_gaussianPDFReal_space hv (z i) 0
  have h := hscalar.mul_const
    (∏ j ∈ Finset.univ.erase i, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j))
  rw [show productGaussianDensityDeriv v hv i z =
      (-z i / v * gaussianPDFReal 0 ⟨v, hv.le⟩ (z i)) *
        ∏ j ∈ Finset.univ.erase i, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) by
      unfold productGaussianDensityDeriv productGaussianDensity
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring]
  simpa only [← hprod] using h

/-- The positive-variance product Gaussian density is integrable and has mass one.
This supplies the density normalization used in [BI-4.6]. -/
theorem integrable_productGaussianDensity_and_integral_provider
    (n : ℕ) (v : ℝ) (hv : 0 < v) :
    Integrable (productGaussianDensity (n := n) v hv) ∧
      (∫ z : Fin n → ℝ, productGaussianDensity v hv z) = 1 := by
  -- Fubini applies to the product of integrable one-dimensional densities.
  have hint : Integrable (productGaussianDensity (n := n) v hv) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 ⟨v, hv.le⟩)
  have hmass : (∫ z : Fin n → ℝ, productGaussianDensity v hv z) = 1 := by
    unfold productGaussianDensity
    rw [integral_fintype_prod_volume_eq_prod]
    have hone : ∀ _ : Fin n, (∫ x : ℝ, gaussianPDFReal 0 ⟨v, hv.le⟩ x) = 1 :=
      fun _ => integral_gaussianPDFReal_eq_one 0 (by
        intro hzero
        exact hv.ne' (congrArg (fun t : NNReal => (t : ℝ)) hzero))
    rw [Finset.prod_congr rfl (fun j _ => hone j)]
    exact Finset.prod_const_one
  exact ⟨hint, hmass⟩

private theorem density_nonneg {n : ℕ} (v : ℝ) (hv : 0 < v) (z : Fin n → ℝ) :
    0 ≤ productGaussianDensity v hv z :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

private theorem scalar_weight_bound (A T : ℝ) (hA : 0 ≤ A)
    (v : ℝ) (hv : 0 < v) (hvT : v ≤ T) (x : ℝ) :
    gaussianPDFReal 0 ⟨v, hv.le⟩ x *
        Real.exp (A * |x| + 2 * (|x| / Real.sqrt v)) ≤
      (2 * Real.exp ((A * Real.sqrt T + 2) ^ 2)) *
        gaussianPDFReal 0 ⟨4 * v, by positivity⟩ x := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsT : Real.sqrt v ≤ Real.sqrt T := Real.sqrt_le_sqrt hvT
  have hs2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv.le
  have hp : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * (4 * v)) =
      2 * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (4 * v) = 4 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  -- The scaled Gaussian quotient absorbs the exponential weight by completing the square.
  have hexponent : -x ^ 2 / (2 * v) + (A * |x| + 2 * (|x| / Real.sqrt v)) ≤
      (A * Real.sqrt T + 2) ^ 2 + -x ^ 2 / (2 * (4 * v)) := by
    have hscale : A * |x| ≤ (A * Real.sqrt T) * (|x| / Real.sqrt v) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hs).2
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT hA) (abs_nonneg x)]
    have hsq := sq_nonneg (|x| / Real.sqrt v - 2 * (A * Real.sqrt T + 2))
    have hx2 : (|x| / Real.sqrt v) ^ 2 = x ^ 2 / v := by
      rw [div_pow, sq_abs, hs2]
    rw [show -x ^ 2 / (2 * v) = -(x ^ 2 / v) / 2 by ring,
      show -x ^ 2 / (2 * (4 * v)) = -(x ^ 2 / v) / 8 by ring]
    nlinarith only [hsq, hx2, hscale, sq_nonneg (|x| / Real.sqrt v)]
  simp only [gaussianPDFReal, sub_zero]
  change (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v)) *
      Real.exp (A * |x| + 2 * (|x| / Real.sqrt v)) ≤
    (2 * Real.exp ((A * Real.sqrt T + 2) ^ 2)) *
      ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ * Real.exp (-x ^ 2 / (2 * (4 * v))))
  rw [hnorm]
  have hcancel : 2 * (2 * Real.sqrt (2 * Real.pi * v))⁻¹ =
      (Real.sqrt (2 * Real.pi * v))⁻¹ := by field_simp
  calc
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-x ^ 2 / (2 * v) + (A * |x| + 2 * (|x| / Real.sqrt v))) := by
      simp only [Real.exp_add]; ring
    _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp ((A * Real.sqrt T + 2) ^ 2 + -x ^ 2 / (2 * (4 * v))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexponent) (inv_nonneg.2 hp.le)
    _ = _ := by
      rw [Real.exp_add]
      linear_combination Real.exp ((A * Real.sqrt T + 2) ^ 2) * Real.exp (-x ^ 2 / (2 * (4 * v))) * hcancel


/-- Exponential weights and one additional spatial-distance factor can be absorbed
by a product Gaussian of four times the variance. The constant is uniform over
positive variances bounded by `T`, coordinates, and spatial points.
These are the pointwise heat-kernel bounds in [BI-4.6]. -/
theorem productGaussianDensity_weighted_bounds_provider
    (n : ℕ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : ℝ) (hv : 0 < v), v ≤ T →
        (∀ z : Fin n → ℝ,
          productGaussianDensity v hv z *
              Real.exp (A * ‖WithLp.toLp 1 z‖) ≤
            C * productGaussianDensity (4 * v) (by positivity) z) ∧
        (∀ (i : Fin n) (z : Fin n → ℝ),
          |productGaussianDensityDeriv v hv i z| *
              Real.exp (A * ‖WithLp.toLp 1 z‖) ≤
            (C / Real.sqrt v) *
              productGaussianDensity (4 * v) (by positivity) z ∧
          |productGaussianDensityDeriv v hv i z| *
              ‖WithLp.toLp 1 z‖ *
              Real.exp (A * ‖WithLp.toLp 1 z‖) ≤
            C * productGaussianDensity (4 * v) (by positivity) z) := by
  classical
  let D := 2 * Real.exp ((A * Real.sqrt T + 2) ^ 2)
  have hB : 0 < A * Real.sqrt T + 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hA (Real.sqrt_pos.2 hT).le) (by norm_num)
  have hD : 0 < D := by
    apply mul_pos (by norm_num)
    exact lt_of_lt_of_le zero_lt_one
      (Real.one_le_exp_iff.2 (sq_pos_of_pos hB).le)
  refine ⟨D ^ n, pow_pos hD n, ?_⟩
  intro v hv hvT
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hs2 := Real.sq_sqrt hv.le
  -- Multiply the one-coordinate scaled Gaussian bounds.
  have hmajor (z : Fin n → ℝ) :
      productGaussianDensity v hv z *
          Real.exp (A * ‖WithLp.toLp 1 z‖ + 2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) ≤
        D ^ n * productGaussianDensity (4 * v) (by positivity) z := by
    have h := Finset.prod_le_prod₀
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
        scalar_weight_bound A T hA v hv hvT (z j))
    have hnorm : ‖WithLp.toLp 1 z‖ = ∑ j, |z j| := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 z)
    simpa only [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_div, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hnorm, productGaussianDensity, D, mul_pow] using h
  have hpoly (z : Fin n → ℝ) :
      ‖WithLp.toLp 1 z‖ / Real.sqrt v ≤ Real.exp (‖WithLp.toLp 1 z‖ / Real.sqrt v) := by
    linarith only [Real.add_one_le_exp (‖WithLp.toLp 1 z‖ / Real.sqrt v)]
  have hcoord (i : Fin n) (z : Fin n → ℝ) : |z i| ≤ ‖WithLp.toLp 1 z‖ := by
    rw [PiLp.norm_eq_of_L1]
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
  have hderiv (i : Fin n) (z : Fin n → ℝ) :
      |productGaussianDensityDeriv v hv i z| =
        |z i| / v * productGaussianDensity v hv z := by
    rw [productGaussianDensityDeriv, abs_mul, abs_div, abs_neg,
      abs_of_pos hv, abs_of_nonneg (density_nonneg v hv z)]
  constructor
  · intro z
    apply le_trans _ (hmajor z)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))) (density_nonneg v hv z)
  · intro i z
    have ht : 0 ≤ ‖WithLp.toLp 1 z‖ / Real.sqrt v := by positivity
    have hfirst : |z i| / v ≤
        Real.exp (2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) / Real.sqrt v := by
      have h := (div_le_div_of_nonneg_right (hcoord i z) hs.le).trans (hpoly z)
      have he : Real.exp (‖WithLp.toLp 1 z‖ / Real.sqrt v) ≤
          Real.exp (2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) :=
        Real.exp_le_exp.2 (by linarith only [ht])
      have hdiv := div_le_div_of_nonneg_right (h.trans he) hs.le
      simpa only [div_div, ← pow_two, hs2] using hdiv
    have hsecond : |z i| / v * ‖WithLp.toLp 1 z‖ ≤
        Real.exp (2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) := by
      have hsq := mul_le_mul (hpoly z) (hpoly z) ht (Real.exp_pos _).le
      rw [← Real.exp_add, ← two_mul] at hsq
      have hcoord' := mul_le_mul_of_nonneg_right (hcoord i z) (norm_nonneg (WithLp.toLp 1 z))
      have hdiv := div_le_div_of_nonneg_right hcoord' hv.le
      have halg : ‖WithLp.toLp 1 z‖ * ‖WithLp.toLp 1 z‖ / v =
          (‖WithLp.toLp 1 z‖ / Real.sqrt v) * (‖WithLp.toLp 1 z‖ / Real.sqrt v) := by
        rw [← mul_div_mul_comm, ← pow_two (Real.sqrt v), hs2]
      rw [halg] at hdiv
      exact (by simpa only [div_mul_eq_mul_div] using hdiv.trans hsq)
    rw [hderiv]
    constructor
    · conv_rhs => rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hs).2
      calc
        _ ≤ (Real.exp (2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) / Real.sqrt v *
            productGaussianDensity v hv z * Real.exp (A * ‖WithLp.toLp 1 z‖)) * Real.sqrt v := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfirst (density_nonneg v hv z))
              (Real.exp_pos _).le) hs.le
        _ = productGaussianDensity v hv z *
            Real.exp (A * ‖WithLp.toLp 1 z‖ + 2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) := by
          rw [Real.exp_add]; field_simp
        _ ≤ _ := hmajor z
    · calc
        _ = (|z i| / v * ‖WithLp.toLp 1 z‖) * productGaussianDensity v hv z *
            Real.exp (A * ‖WithLp.toLp 1 z‖) := by ring
        _ ≤ Real.exp (2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) *
            productGaussianDensity v hv z * Real.exp (A * ‖WithLp.toLp 1 z‖) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsecond (density_nonneg v hv z))
            (Real.exp_pos _).le
        _ = productGaussianDensity v hv z *
            Real.exp (A * ‖WithLp.toLp 1 z‖ + 2 * (‖WithLp.toLp 1 z‖ / Real.sqrt v)) := by
          rw [Real.exp_add]; ring
        _ ≤ _ := hmajor z


private theorem integrate_majorant {n : ℕ} (v : ℝ) (hv : 0 < v)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (c : ℝ) (hb : ∀ z, f z ≤ c * productGaussianDensity v hv z) :
    Integrable f ∧ (∫ z, f z) ≤ c := by
  have hd := integrable_productGaussianDensity_and_integral_provider n v hv
  have hint : Integrable f := (hd.1.const_mul c).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn z)] using hb z)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ z, c * productGaussianDensity v hv z :=
      integral_mono hint (hd.1.const_mul c) hb
    _ = c := by rw [integral_const_mul, hd.2, mul_one]

/-- The exponentially weighted density and coordinate derivatives are integrable.
Their integrals obey uniform bounds, with the derivative singularity removed
when an additional spatial-distance factor is present. Used in [BI-4.6]. -/
theorem productGaussianDensity_weighted_integral_bounds_provider
    (n : ℕ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : ℝ) (hv : 0 < v), v ≤ T →
        (Integrable (fun z : Fin n → ℝ =>
          productGaussianDensity v hv z *
            Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
          (∫ z : Fin n → ℝ,
            productGaussianDensity v hv z *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤ C) ∧
        (∀ i : Fin n,
          (Integrable (fun z : Fin n → ℝ =>
            |productGaussianDensityDeriv v hv i z| *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
            (∫ z : Fin n → ℝ,
              |productGaussianDensityDeriv v hv i z| *
                Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤
              C / Real.sqrt v) ∧
          (Integrable (fun z : Fin n → ℝ =>
            |productGaussianDensityDeriv v hv i z| *
              ‖WithLp.toLp 1 z‖ *
              Real.exp (A * ‖WithLp.toLp 1 z‖)) ∧
            (∫ z : Fin n → ℝ,
              |productGaussianDensityDeriv v hv i z| *
                ‖WithLp.toLp 1 z‖ *
                Real.exp (A * ‖WithLp.toLp 1 z‖)) ≤ C)) := by
  obtain ⟨C, hC, hb⟩ := productGaussianDensity_weighted_bounds_provider n A T hA hT
  refine ⟨C, hC, ?_⟩
  intro v hv hvT
  obtain ⟨hzero, hderiv⟩ := hb v hv hvT
  -- Integrate the pointwise majorants against the normalized enlarged density.
  have hdcont : Continuous (productGaussianDensity (n := n) v hv) := by
    unfold productGaussianDensity gaussianPDFReal
    fun_prop
  have hgcont (i : Fin n) : Continuous (productGaussianDensityDeriv v hv i) := by
    unfold productGaussianDensityDeriv
    exact ((continuous_apply i).neg.div_const v).mul hdcont
  have hncont : Continuous (fun z : Fin n → ℝ => ‖WithLp.toLp 1 z‖) := by
    simp_rw [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
    fun_prop
  constructor
  · apply integrate_majorant (4 * v) (by positivity) _ _ _ C hzero
    · exact hdcont.mul (continuous_const.mul hncont).rexp
    · intro z
      exact mul_nonneg (density_nonneg v hv z) (Real.exp_pos _).le
  · intro i
    constructor
    · apply integrate_majorant (4 * v) (by positivity) _ _ _ (C / Real.sqrt v)
        (fun z => (hderiv i z).1)
      · exact (hgcont i).abs.mul (continuous_const.mul hncont).rexp
      · intro z; positivity
    · apply integrate_majorant (4 * v) (by positivity) _ _ _ C
        (fun z => (hderiv i z).2)
      · exact ((hgcont i).abs.mul hncont).mul
          (continuous_const.mul hncont).rexp
      · intro z; positivity


end GaussianAnalysis
end
