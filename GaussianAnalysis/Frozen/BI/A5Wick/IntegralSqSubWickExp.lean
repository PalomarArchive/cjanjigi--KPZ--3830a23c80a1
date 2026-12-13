-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.WickAux

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integral_sq_sub_wickExp {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (h g : H) :
    Integrable (fun ω => (wickExp W h ω - wickExp W g ω) ^ 2) P ∧
    (∫ ω, (wickExp W h ω - wickExp W g ω) ^ 2 ∂P) =
      Real.exp (‖h‖ ^ 2) + Real.exp (‖g‖ ^ 2) -
        2 * Real.exp (inner ℝ h g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_sq_sub_wickExp_provider P W hW h g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
