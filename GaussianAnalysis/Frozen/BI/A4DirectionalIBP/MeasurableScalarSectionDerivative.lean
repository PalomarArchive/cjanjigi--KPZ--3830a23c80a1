-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem measurable_scalarSectionDerivative {R : Type*} [MeasurableSpace R]
    (q : ℝ × R → ℝ) (hq : Measurable q) :
    Measurable (scalarSectionDerivative q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.measurable_scalarSectionDerivative_provider q hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
