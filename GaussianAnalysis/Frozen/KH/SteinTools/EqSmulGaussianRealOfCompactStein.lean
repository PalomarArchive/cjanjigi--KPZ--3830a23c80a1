-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.KH.SteinTools.SatisfiesCompactSteinIdentity
public import Mathlib.Probability.Distributions.Gaussian.Real
import GaussianAnalysis.Characterization.SteinTools

@[expose] public section

open MeasureTheory ProbabilityTheory NNReal

namespace GaussianAnalysis

theorem eq_smul_gaussianReal_of_compact_stein
    (ν : Measure ℝ) [IsFiniteMeasure ν] (m : ℝ) (v : ℝ≥0)
    (hFirst : Integrable (fun x : ℝ => x) ν)
    (hcompact : satisfies_compact_stein_identity id m v ν) :
    ν = ν Set.univ • gaussianReal m v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.eq_smul_gaussianReal_of_compact_stein_provider ν m v hFirst hcompact
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
