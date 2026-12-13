-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem basisSeriesRepresentative_spec {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]
    [MeasurableSpace Ω]
    (P : Measure Ω) (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) :
    (∀ᵐ ω ∂P,
      Tendsto (fun n => basisPartialSum b W n h ω)
        atTop (𝓝 (W h ω))) ∧
    Tendsto
      (fun n =>
        eLpNorm (fun ω => basisPartialSum b W n h ω - W h ω) 2 P)
      atTop (𝓝 0) ∧
    basisSeriesRepresentative b W h =ᵐ[P] W h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.basisSeriesRepresentative_spec_provider P b W hW h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
