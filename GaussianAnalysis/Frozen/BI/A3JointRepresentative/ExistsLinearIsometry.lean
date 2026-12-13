-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem IsIsonormalProcess.exists_linearIsometry {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) :
    ∃! T : H →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ h, (T h : Ω → ℝ) =ᵐ[P] W h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.IsIsonormalProcess.exists_linearIsometry_provider P W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
