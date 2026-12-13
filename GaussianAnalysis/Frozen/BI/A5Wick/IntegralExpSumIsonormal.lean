-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.WickAux

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integral_exp_sum_isonormal {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (c : Fin n → ℝ) (h : Fin n → H) :
    Integrable (fun ω => Real.exp (∑ i, c i * W (h i) ω)) P ∧
    (∫ ω, Real.exp (∑ i, c i * W (h i) ω) ∂P) =
      Real.exp (‖∑ i, c i • h i‖ ^ 2 / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_exp_sum_isonormal_provider P W hW n c h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
