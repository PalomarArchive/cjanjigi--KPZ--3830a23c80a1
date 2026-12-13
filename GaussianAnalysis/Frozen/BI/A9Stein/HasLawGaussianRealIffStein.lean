-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem hasLaw_gaussianReal_iff_stein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0) :
    HasLaw X (gaussianReal m v) P ↔
      Integrable X P ∧ satisfies_stein_identity X m v P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.hasLaw_gaussianReal_iff_stein_provider X m v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
