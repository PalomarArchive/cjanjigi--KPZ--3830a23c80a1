-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem measurable_basisSeriesRepresentative {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Encodable ι]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    (b : HilbertBasis ι ℝ H) (W : H → Ω → ℝ)
    (hW : ∀ i, Measurable (W (b i))) :
    Measurable
      (fun z : H × Ω => basisSeriesRepresentative b W z.1 z.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
