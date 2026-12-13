module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import GaussianAnalysis.HeatKernel.PointwiseBounds

/-! Elementary facts about the heat kernel accompanying `eq:FK`, and its Gaussian adapters. -/

@[expose] public section
namespace GreensCDRP
open ProbabilityTheory

/-- The heat kernel accompanying `eq:FK` is the centered Gaussian density at positive times. -/
theorem heat_eq_centered_gaussianPDFReal {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    heat τ x = gaussianPDFReal 0 (NNReal.mk τ hτ.le) x := by
  unfold heat gaussianPDFReal
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ)]
  simp only [NNReal.coe_mk, mul_one, sub_zero]

namespace HeatKernel

/-- The positive-time formula for the heat kernel accompanying `eq:FK`. -/
theorem heat_eq_of_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    heat τ x = (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(x ^ 2) / (2 * τ)) := by
  unfold heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ), mul_one]

/-- The heat kernel accompanying `eq:FK` vanishes at nonpositive times. -/
theorem heat_eq_zero_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x : ℝ) : heat τ x = 0 := by
  unfold heat
  rw [Set.indicator_of_notMem (Set.notMem_Ioi.2 hτ), mul_zero]

/-- The heat kernel accompanying `eq:FK` is nonnegative at every time. -/
theorem heat_nonneg (τ x : ℝ) : 0 ≤ heat τ x := by
  unfold heat
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (Real.exp_pos _).le) (Set.indicator_nonneg (fun _ _ => zero_le_one) τ)

/-- The heat kernel accompanying `eq:FK` is positive at positive times. -/
theorem heat_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 < heat τ x := by
  rw [heat_eq_of_pos hτ]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)

/-- Positivity of the heat kernel accompanying `eq:FK` is equivalent to positivity of its time. -/
theorem heat_pos_iff (τ x : ℝ) : 0 < heat τ x ↔ 0 < τ := by
  constructor
  · intro h
    by_contra hτ
    rw [heat_eq_zero_of_nonpos (le_of_not_gt hτ)] at h
    exact (lt_irrefl 0) h
  · intro hτ
    exact heat_pos hτ x

/-- At any fixed time, the heat kernel accompanying `eq:FK` is continuous in space. -/
theorem continuous_heat_space (τ : ℝ) : Continuous (heat τ) := by
  unfold heat
  fun_prop

/-- Gaussian domination used for ICM data in `lem:uniq`, with exponent `−z²/(4u)`. -/
theorem heat_le_gaussian_weight {u : ℝ} (hu : 0 < u) (x z : ℝ) :
    heat u (x - z) ≤ (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
      Real.exp (-(1 / (4 * u) * z ^ 2)) := by
  rw [heat_eq_centered_gaussianPDFReal hu]
  exact GaussianAnalysis.gaussianPDFReal_le_gaussian_weight (u := ⟨u, hu.le⟩) hu x z

end HeatKernel

/-- The heat kernel accompanying `eq:FK` is symmetric in the displacement of its endpoints. -/
theorem heat_sub_comm (t x y : ℝ) : heat t (y - x) = heat t (x - y) := by
  by_cases ht : 0 < t
  · simp only [heat_eq_centered_gaussianPDFReal ht]
    exact GaussianAnalysis.gaussianPDFReal_centered_sub_comm _ x y
  · simp only [HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt ht)]

end GreensCDRP
end
