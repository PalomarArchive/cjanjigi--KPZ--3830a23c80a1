module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.NormNum

/-!
# Standard Gaussian second moments

Transport the standard Gaussian second moment along a prescribed law, retaining
integrability. This is the coordinate input used in `sec:WNsetting`.
-/

@[expose] public section

namespace ProbabilityTheory.HasLaw

open MeasureTheory

/-- A standard Gaussian variable has an integrable square with integral one,
as used for the Gaussian coordinates in `sec:WNsetting`. -/
theorem standard_gaussian_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) = 1 := by
  -- The standard law has finite second moment, equal to its variance.
  have hLp : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  -- Transport both integrability and the second-moment value through the law.
  refine ⟨hX.integrable_comp hLp.integrable_sq, ?_⟩
  calc
    (∫ ω, X ω ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
      hX.integral_comp ((measurable_id.pow_const 2).aestronglyMeasurable)
    _ = 1 := by simpa only [sub_zero, NNReal.coe_one] using hv

end ProbabilityTheory.HasLaw
