module

public import HermiteSobolev.Measure.L2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Real Schwartz pairings in L²

The same pairing and representative calculations apply on the line and plane
in `sec:WNsetting`. Polynomial multiplication also gives the integrability
needed for the weighted expression in `eq:SobWe`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HermiteSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [μ.HasTemperateGrowth]

/-- Real Schwartz products are integrable, for the pairings in `sec:WNsetting`. -/
theorem schwartz_integrable_product (f g : SchwartzMap E ℝ) :
    Integrable (fun x => f x * g x) μ :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- The real L² pairing of Schwartz functions is their product integral
(`sec:WNsetting`). -/
theorem schwartz_inner_toLp_eq_integral (f g : SchwartzMap E ℝ) :
    Integrable (fun x => f x * g x) μ ∧
      inner ℝ (f.toLp 2 μ) (g.toLp 2 μ) = ∫ x, f x * g x ∂μ := by
  refine ⟨schwartz_integrable_product f g, ?_⟩
  -- Replace both L² representatives by the original Schwartz functions.
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 μ, g.coeFn_toLp 2 μ] with x hf hg
  rw [hf, hg]
  simp only [Real.inner_apply]

/-- The square integral of a real Schwartz function is its squared L² norm
(`eq:norm2`, `eq:SobWe`). -/
theorem schwartz_integrable_sq_and_integral_eq_norm_sq (f : SchwartzMap E ℝ) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) = ‖f.toLp 2 μ‖ ^ 2 := by
  have hpair := schwartz_inner_toLp_eq_integral (μ := μ) f f
  refine ⟨(f.memLp 2 μ).integrable_sq, ?_⟩
  simpa only [real_inner_self_eq_norm_sq, ← pow_two] using hpair.2.symm

/-- A temperate weight times a Schwartz product is integrable (`eq:SobWe`). -/
theorem schwartz_integrable_weight_product (p : E → ℝ) (hp : p.HasTemperateGrowth)
    (f g : SchwartzMap E ℝ) : Integrable (fun x => p x * f x * g x) μ := by
  -- Multiplication by the weight preserves Schwartz space.
  simpa only [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul] using
    (schwartz_integrable_product (μ := μ) (SchwartzMap.smulLeftCLM ℝ p f) g)

/-- A temperate weight times a squared Schwartz function is integrable
(`eq:SobWe`). -/
theorem schwartz_integrable_weight_sq (p : E → ℝ) (hp : p.HasTemperateGrowth)
    (f : SchwartzMap E ℝ) : Integrable (fun x => p x * f x ^ 2) μ := by
  simpa only [pow_two, mul_assoc] using schwartz_integrable_weight_product (μ := μ) p hp f f

end HermiteSobolev
