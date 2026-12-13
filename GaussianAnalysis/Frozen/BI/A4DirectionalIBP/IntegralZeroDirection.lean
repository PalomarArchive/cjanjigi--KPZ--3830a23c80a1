-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem IsIsonormalProcess.integral_zero_direction {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (Q : Ω → ℝ) :
    (fun ω => W 0 ω * Q ω) =ᵐ[P] (fun _ => (0 : ℝ)) ∧
    Integrable (fun ω => W 0 ω * Q ω) P ∧
    (∫ ω, W 0 ω * Q ω ∂P) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.integral_zero_direction_provider P W hW Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
