-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem IsIsonormalProcess.direction_decomposition {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) :
    ‖unitDirection g‖ = 1 ∧
    HasLaw (W (unitDirection g)) (gaussianReal 0 1) P ∧
    Measurable (orthogonalResidual W g) ∧
    IndepFun (W (unitDirection g)) (orthogonalResidual W g) P ∧
    (∀ h : H, W h =ᵐ[P] fun ω =>
      orthogonalResidual W g ω h +
        W (unitDirection g) ω * inner ℝ h (unitDirection g)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.direction_decomposition_provider P W hW g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
