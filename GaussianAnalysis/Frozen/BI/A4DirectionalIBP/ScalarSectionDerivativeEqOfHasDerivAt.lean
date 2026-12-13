-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem scalarSectionDerivative_eq_of_hasDerivAt {R : Type*}
    (q : ℝ × R → ℝ) (b : ℝ) (r : R) (d : ℝ)
    (hd : HasDerivAt (fun x => q (x, r)) d b) :
    scalarSectionDerivative q (b, r) = d :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.scalarSectionDerivative_eq_of_hasDerivAt_provider q b r d hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
