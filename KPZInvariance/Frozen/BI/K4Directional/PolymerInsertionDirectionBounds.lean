-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem polymer_insertion_direction_bounds (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) (noise : PolymerNoise) :
    Continuous (polymerInsertionDirection φ ε s T noise) ∧
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
      (∀ X, ‖polymerInsertionDirection φ ε s T noise X‖ ≤ N) ∧
      ∀ X₁ X₂, |polymerShiftCoefficient φ ε s T
        (polymerInsertionDirection φ ε s T noise X₁) X₂| ≤ M :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymer_insertion_direction_bounds_provider φ ε s T noise
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
