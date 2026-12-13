module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Density form of Gaussian convolution, the deterministic H24a input. -/
@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Completing the square: the product of two centred Gaussian densities, as a function of the
middle point `z`, is the density of variance `a + b` at `x - y` times a Gaussian density in `z`
with mean `(b x + a y)/(a + b)` and variance `a b/(a + b)`. This is the Gaussian
product calculation used in `eq:musat-2` and the convolution step of `prop:IC`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (x y z : ℝ) :
    gaussianPDFReal 0 a (x - z) * gaussianPDFReal 0 b (z - y) =
      gaussianPDFReal 0 (a + b) (x - y) *
        gaussianPDFReal (((b : ℝ) * x + a * y) / (a + b)) (a * b / (a + b)) z := by
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hab : (0 : ℝ) < (a : ℝ) + b := add_pos ha' hb'
  have hpi : 0 < Real.pi := Real.pi_pos
  -- The normalizing factors agree under the product variance.
  have hsq : Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * b) =
      Real.sqrt (2 * Real.pi * ((a : ℝ) + b)) *
        Real.sqrt (2 * Real.pi * ((a : ℝ) * b / (a + b))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  -- Complete the square in the middle point.
  have hexp : -(x - z) ^ 2 / (2 * (a : ℝ)) + -(z - y) ^ 2 / (2 * (b : ℝ)) =
      -(x - y) ^ 2 / (2 * ((a : ℝ) + b)) +
        -(z - ((b : ℝ) * x + a * y) / (a + b)) ^ 2 / (2 * ((a : ℝ) * b / (a + b))) := by
    field_simp
    ring
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, sub_zero]
  calc _ = (Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * b))⁻¹ *
        Real.exp (-(x - z) ^ 2 / (2 * (a : ℝ)) + -(z - y) ^ 2 / (2 * (b : ℝ))) := by
        rw [Real.exp_add, mul_inv]
        ring
    _ = _ := by
        rw [hsq, hexp, Real.exp_add, mul_inv]
        ring

/-- The Gaussian product identity with the second endpoint at zero, as used in the
weighted convolution of `eq:musat-2`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal_zero (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ) :
    gaussianPDFReal 0 a (x - z) * gaussianPDFReal 0 b z =
      gaussianPDFReal 0 (a + b) x *
        gaussianPDFReal ((b : ℝ) * x / (a + b)) (a * b / (a + b)) z := by
  simpa only [sub_zero, mul_zero, add_zero] using
    gaussianPDFReal_mul_gaussianPDFReal a b ha hb x 0 z

/-- The integral of two Gaussian transition densities is the density with summed variance,
with integrability included; this is the Gaussian convolution used in `prop:IC`. -/
theorem gaussianPDFReal_convolution (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) :
    Integrable (fun z : ℝ => gaussianPDFReal 0 a (x - z) *
      gaussianPDFReal 0 b (z - y)) ∧
    (∫ z : ℝ, gaussianPDFReal 0 a (x - z) * gaussianPDFReal 0 b (z - y)) =
      gaussianPDFReal 0 (a + b) (x - y) := by
  have hv : a * b / (a + b) ≠ 0 :=
    (div_pos (mul_pos ha hb) (add_pos ha hb)).ne'
  have hkey := gaussianPDFReal_mul_gaussianPDFReal a b ha hb x y
  refine ⟨((integrable_gaussianPDFReal _ _).const_mul _).congr
    (Filter.Eventually.of_forall fun z => (hkey z).symm), ?_⟩
  simp_rw [hkey]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

end GaussianAnalysis
end
