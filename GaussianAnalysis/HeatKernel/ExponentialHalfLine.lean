module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exponential moments of translated Gaussian densities and bounds on the opposite half-line. -/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem integral_gaussianPDFReal_sub_mul_exp :
    ∀ (v : ℝ≥0), v ≠ 0 → ∀ c x : ℝ,
      Integrable (fun y : ℝ =>
        ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)) ∧
      (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
        Real.exp (c * y)) = Real.exp (c * x + (v : ℝ) * c ^ 2 / 2) := by
  intro v hv c x
  have hk : ∀ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) =
      ProbabilityTheory.gaussianPDFReal x v y := by
    intro y
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero]
    congr 2
    ring
  have he := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := x) (v := v) c
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero x hv] at he
  have hi := (integrable_withDensity_iff_integrable_smul'
    (ProbabilityTheory.measurable_gaussianPDF x v)
    (ae_of_all _ (fun y => ProbabilityTheory.gaussianPDF_lt_top))).mp he
  constructor
  · simpa only [hk, ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul] using hi
  · calc
      (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) =
          ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal x v y * Real.exp (c * y) := by
            simp only [hk]
      _ = ∫ y : ℝ, Real.exp (c * y) ∂(ProbabilityTheory.gaussianReal x v) := by
            simpa only [smul_eq_mul] using
              (ProbabilityTheory.integral_gaussianReal_eq_integral_smul
                (f := fun y : ℝ => Real.exp (c * y)) hv).symm
      _ = Real.exp (x * c + (v : ℝ) * c ^ 2 / 2) := by
            exact congrFun
              (ProbabilityTheory.mgf_id_gaussianReal (μ := x) (v := v)) c
      _ = Real.exp (c * x + (v : ℝ) * c ^ 2 / 2) := by rw [mul_comm x c]

/-- In the opposite half-line, the Gaussian density at `x - y` is at most the
centered density at `y` times the Gaussian decay factor in `x`. -/
theorem setIntegral_gaussianPDFReal_sub_mul_exp_opposite_le :
    ∀ (v : ℝ≥0), v ≠ 0 → ∀ c x : ℝ,
      (0 ≤ x →
        IntegrableOn (fun y : ℝ =>
          ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)) (Set.Iic 0) ∧
        (∫ y : ℝ in Set.Iic 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) ≤ Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + (v : ℝ) * c ^ 2 / 2)) ∧
      (x ≤ 0 →
        IntegrableOn (fun y : ℝ =>
          ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)) (Set.Ioi 0) ∧
        (∫ y : ℝ in Set.Ioi 0, ProbabilityTheory.gaussianPDFReal 0 v (x - y) *
          Real.exp (c * y)) ≤ Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + (v : ℝ) * c ^ 2 / 2)) := by
  intro v hv c x
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
  let F : ℝ → ℝ := fun y => ProbabilityTheory.gaussianPDFReal 0 v (x - y) * Real.exp (c * y)
  let G : ℝ → ℝ := fun y => ProbabilityTheory.gaussianPDFReal 0 v y * Real.exp (c * y)
  let A : ℝ := Real.exp (-(x ^ 2) / (2 * (v : ℝ)))
  have hF : Integrable F := (integral_gaussianPDFReal_sub_mul_exp v hv c x).1
  have hG0 := integral_gaussianPDFReal_sub_mul_exp v hv c 0
  have heven (y : ℝ) : ProbabilityTheory.gaussianPDFReal 0 v (0 - y) =
      ProbabilityTheory.gaussianPDFReal 0 v y := by
    simp [ProbabilityTheory.gaussianPDFReal]
  have hG : Integrable G := by simpa only [G, heven] using hG0.1
  have hGif : (∫ y, G y) = Real.exp ((v : ℝ) * c ^ 2 / 2) := by
    simpa only [G, heven, mul_zero, zero_add] using hG0.2
  have hAG : Integrable (fun y => A * G y) := hG.const_mul A
  have hG_nonneg : ∀ y, 0 ≤ A * G y := fun y => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
  have hcomp (y : ℝ) (hxy : x * y ≤ 0) : F y ≤ A * G y := by
    simp only [F, G, A, ProbabilityTheory.gaussianPDFReal, sub_zero]
    calc
      _ ≤ ((Real.sqrt (2 * Real.pi * ↑v))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * ↑v) + -(y ^ 2) / (2 * ↑v))) * Real.exp (c * y) := by
        gcongr
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  have hbound (s : Set ℝ) (hs : MeasurableSet s) (hxy : ∀ y ∈ s, x * y ≤ 0) :
      IntegrableOn F s ∧ ∫ y in s, F y ≤ Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + (v : ℝ) * c ^ 2 / 2) := by
    refine ⟨hF.integrableOn, ?_⟩
    calc
      _ ≤ ∫ y in s, A * G y := setIntegral_mono_on hF.integrableOn hAG.integrableOn hs
        (fun y hy => hcomp y (hxy y hy))
      _ ≤ ∫ y, A * G y := setIntegral_le_integral hAG (ae_of_all _ hG_nonneg)
      _ = _ := by rw [integral_const_mul, hGif]; dsimp only [A]; rw [← Real.exp_add]
  exact ⟨fun hx => hbound _ measurableSet_Iic (fun _ hy => mul_nonpos_of_nonneg_of_nonpos hx hy),
    fun hx => hbound _ measurableSet_Ioi
      (fun _ hy => mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt (Set.mem_Ioi.mp hy)))⟩

end GaussianAnalysis
end
