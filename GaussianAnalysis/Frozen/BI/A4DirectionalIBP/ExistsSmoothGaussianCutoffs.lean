-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.IntegrationByParts.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

namespace GaussianAnalysis

theorem exists_smooth_gaussian_cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∃ χ : ℕ → ℝ → ℝ, ∀ n : ℕ, 1 ≤ n →
      IsGaussianCutoff C n (χ n) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_smooth_gaussian_cutoffs_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
