module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real L² square integrals

The real L² inner product identifies the square integral with the squared norm.
This adapter keeps integrability explicit in the uses of `eq:norm2` and `eq:SobWe`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.L2

/-- A real L² function has an integrable square whose integral is its squared
norm, as used in `eq:norm2` and `eq:SobWe`. -/
theorem integrable_sq_and_integral_eq_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω →₂[μ] ℝ) :
    Integrable (fun ω => f ω ^ 2) μ ∧ (∫ ω, f ω ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  -- Specialize the L² inner product to the same function in both arguments.
  refine ⟨(Lp.memLp f).integrable_sq, ?_⟩
  simpa only [inner_def, Real.inner_apply, ← pow_two] using real_inner_self_eq_norm_sq f

end MeasureTheory.L2
