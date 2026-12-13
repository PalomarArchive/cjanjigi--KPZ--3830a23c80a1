module

public import HermiteSobolev.Space.SobolevLower
public import HermiteSobolev.Space.SobolevUpper
public import HermiteSobolev.Space.CoreNorms

/-!
# Weighted Sobolev equivalence on the Schwartz core

The two oscillator bounds and `eq:norm2` give `eq:SobWe` with uniform constants.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The weighted Sobolev norm equivalence of `eq:SobWe` in `sec:WNsetting`. -/
theorem SchwartzEmbedding.norm_sq_equiv_weightedSobolev (J : SchwartzEmbedding) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Schwartz,
      ∃ E, HasWeightedSobolevNormSq f E ∧
        c * E ≤ ‖J.val f‖ ^ 2 ∧ ‖J.val f‖ ^ 2 ≤ C * E := by
  -- Choose the uniform constants before choosing the Schwartz test.
  obtain ⟨C_lower, hC_lower, h_lower⟩ := sobolev_energy_le_oscillator
  obtain ⟨C_upper, hC_upper, h_upper⟩ := oscillator_le_sobolev_energy
  refine ⟨1 / C_lower, C_upper, one_div_pos.mpr hC_lower, hC_upper, ?_⟩
  intro f
  -- The weighted expression is finite by the lower estimate.
  obtain ⟨h_integrable, h_lower_f⟩ := h_lower f
  have h_upper_f := (h_upper f).2
  -- Identify the graph norm with the L² norm of the second oscillator iterate.
  have h_graph : ‖J.val f‖ ^ 2 =
      ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 := by
    rw [(SchwartzEmbedding.norm_sq_eq_integral_sq_oscillator_iterate_two J f).2,
      ← (schwartz_integrable_sq_and_integral_eq_norm_sq (oscillator (oscillator f))).2]
    simp only [sq_abs]
  refine ⟨_, ⟨h_integrable, rfl⟩, ?_, ?_⟩
  · rw [h_graph]
    exact (mul_le_mul_of_nonneg_left h_lower_f (le_of_lt (one_div_pos.mpr hC_lower))).trans_eq
      (by field_simp)
  · rw [h_graph]
    exact h_upper_f

/-- The weighted Sobolev norm equivalence of `eq:SobWe` in `sec:WNsetting`. -/
theorem schwartz_sobolev_norm_equivalence_provider (J : SchwartzEmbedding) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Schwartz,
      ∃ E, HasWeightedSobolevNormSq f E ∧
        c * E ≤ ‖J.val f‖ ^ 2 ∧ ‖J.val f‖ ^ 2 ≤ C * E := by
  exact SchwartzEmbedding.norm_sq_equiv_weightedSobolev J

end HermiteSobolev

end

end
