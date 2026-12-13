-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.WickAux

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem integrable_abs_isonormal_rpow_mul_wickExp_rpow {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g h : H) (p q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => |W g ω| ^ q * wickExp W h ω ^ p) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integrable_abs_isonormal_rpow_mul_wickExp_rpow_provider P W hW g h p q hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
