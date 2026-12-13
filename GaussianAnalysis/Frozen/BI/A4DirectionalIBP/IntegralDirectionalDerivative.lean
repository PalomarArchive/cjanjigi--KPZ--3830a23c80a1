-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem IsIsonormalProcess.integral_directional_derivative {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P)
    (Q : Ω → ℝ) (q : ℝ × ((H → ℝ) × A) → ℝ) (hq : Measurable q)
    (hC1 : HasAEC1ScalarSections (P.map (gaussianResidualWithAux W g U)) q)
    (hQ : Q =ᵐ[P] fun ω => q
      (W (unitDirection g) ω, gaussianResidualWithAux W g U ω))
    (hprod : Integrable (fun ω => W g.val ω * Q ω) P)
    (hderiv : Integrable (gaussianDirectionalDerivative W g U q) P) :
    Integrable (fun ω => W g.val ω * Q ω) P ∧
    Integrable (gaussianDirectionalDerivative W g U q) P ∧
    (∫ ω, W g.val ω * Q ω ∂P) =
      ∫ ω, gaussianDirectionalDerivative W g U q ω ∂P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.integral_directional_derivative_provider P W hW g U hU hWU Q q hq hC1 hQ hprod hderiv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
