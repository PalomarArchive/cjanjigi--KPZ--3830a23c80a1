-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem IsIsonormalProcess.direction_indep_residual_aux {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P) :
    Measurable (gaussianResidualWithAux W g U) ∧
    IndepFun (W (unitDirection g)) (gaussianResidualWithAux W g U) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.direction_indep_residual_aux_provider P W hW g U hU hWU
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
