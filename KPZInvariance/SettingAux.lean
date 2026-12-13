module

public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Polymer.InteriorGreenTest
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure
public import GreensCDRP.MeasureTheory.GaussianWeight
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZInvariance

/-- A linear envelope makes every Gaussian-weighted exponential integrable;
the completing-the-square step in [BI-2.2]. -/
theorem integrable_gaussian_exp_of_linear_envelope
    (f : C(ℝ, ℝ)) (A D : ℝ) (hf : ∀ y, f y ≤ A + D * |y|)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun y => Real.exp (-(a * y ^ 2)) * Real.exp (f y))
      (volume : Measure ℝ) := by
  -- Young's inequality absorbs the linear term into half the Gaussian.
  have hquad (y : ℝ) : D * |y| ≤ a / 2 * y ^ 2 + D ^ 2 / (2 * a) := by
    have heq : a / 2 * y ^ 2 + D ^ 2 / (2 * a) - D * |y| =
        (a * |y| - D) ^ 2 / (2 * a) := by
      field_simp
      rw [← sq_abs y]
      ring
    exact sub_nonneg.mp (heq.symm ▸ (by positivity))
  have hi := (integrable_exp_neg_mul_sq (half_pos ha)).const_mul
    (Real.exp (A + D ^ 2 / (2 * a)))
  apply hi.mono' (by fun_prop)
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hf y, hquad y]

/-- Finiteness of positive extended Green superposition identifies its real
integral and gives strict positivity; [BI-2.2]. -/
theorem green_density_integrable_of_finite
    (z : GreensCDRP.NormalizedGreenFunction) (f : C(ℝ, ℝ))
    (β s t x : ℝ) (hst : s < t) (hf : ∀ y, 0 < f y)
    (hz : ∀ y, 0 < GreensCDRP.normalizedGreen z β s y t x hst.le)
    (hfinite : GreensCDRP.superposition z β s t x hst
      (GreensCDRP.initialDensityMeasure f) < ⊤) :
    Integrable (fun y => GreensCDRP.greenFunction z β s y t x hst * f y)
      (volume : Measure ℝ) ∧
    0 < ∫ y, GreensCDRP.greenFunction z β s y t x hst * f y ∧
    ENNReal.ofReal (∫ y, GreensCDRP.greenFunction z β s y t x hst * f y) =
      GreensCDRP.superposition z β s t x hst (GreensCDRP.initialDensityMeasure f) := by
  have hc : Continuous (fun y => GreensCDRP.greenFunction z β s y t x hst) :=
    (GreensCDRP.continuous_greenFunction_strict_parameters z).comp
      (show Continuous (fun y : ℝ =>
        (⟨(β, s, y, t, x), hst⟩ : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
          p.2.1 < p.2.2.2.1})) by fun_prop)
  have hp (y : ℝ) : 0 < GreensCDRP.greenFunction z β s y t x hst * f y :=
    mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _) (hz y)) (hf y)
  -- Move the continuous density into the positive lower integral.
  have hs : GreensCDRP.superposition z β s t x hst
      (GreensCDRP.initialDensityMeasure f) =
      ∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z β s y t x hst * f y) := by
    unfold GreensCDRP.superposition GreensCDRP.initialDensityMeasure
    change (∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z β s y t x hst)
      ∂volume.withDensity (fun y => ENNReal.ofReal (f y))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ f.continuous.measurable.ennreal_ofReal
      hc.measurable.ennreal_ofReal]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (f y) * ENNReal.ofReal
      (GreensCDRP.greenFunction z β s y t x hst) = _
    rw [← ENNReal.ofReal_mul (hf y).le, mul_comm]
  have hi : Integrable (fun y => GreensCDRP.greenFunction z β s y t x hst * f y)
      (volume : Measure ℝ) :=
    GreensCDRP.integrable_of_lintegral_ofReal_lt_top (hc.mul f.continuous)
      (fun y => (hp y).le) (hs ▸ hfinite)
  refine ⟨hi, ?_, ?_⟩
  · exact integral_pos_of_integrable_nonneg_nonzero (hc.mul f.continuous) hi
      (fun y => (hp y).le) (hp 0).ne'
  · exact (ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun y => (hp y).le))).trans hs.symm

end KPZInvariance
