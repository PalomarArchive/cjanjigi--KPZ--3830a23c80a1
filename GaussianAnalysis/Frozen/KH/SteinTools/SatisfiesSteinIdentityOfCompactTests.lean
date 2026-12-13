-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.SteinTools.SatisfiesCompactSteinIdentity
public import GaussianAnalysis.Characterization.Stein
import GaussianAnalysis.Characterization.SteinTools

@[expose] public section

open MeasureTheory NNReal

namespace GaussianAnalysis

theorem satisfies_stein_identity_of_compact_tests
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0) (hX : Integrable X P)
    (hcompact : satisfies_compact_stein_identity X m v P) :
    satisfies_stein_identity X m v P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.satisfies_stein_identity_of_compact_tests_provider P X m v hX hcompact
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
