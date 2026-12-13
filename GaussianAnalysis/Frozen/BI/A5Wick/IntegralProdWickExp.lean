-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.WickAux

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integral_prod_wickExp {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (h : Fin n → H) :
    Integrable (fun ω => ∏ i, wickExp W (h i) ω) P ∧
    (∫ ω, ∏ i, wickExp W (h i) ω ∂P) =
      Real.exp (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        inner ℝ (h i) (h j)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_prod_wickExp_provider P W hW n h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
