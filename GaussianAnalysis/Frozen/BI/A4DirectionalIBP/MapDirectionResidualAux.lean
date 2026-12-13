-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem IsIsonormalProcess.map_direction_residual_aux {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P) :
    P.map (fun ω => (W (unitDirection g) ω, gaussianResidualWithAux W g U ω)) =
      (gaussianReal 0 1).prod (P.map (gaussianResidualWithAux W g U)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.map_direction_residual_aux_provider P W hW g U hU hWU
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
