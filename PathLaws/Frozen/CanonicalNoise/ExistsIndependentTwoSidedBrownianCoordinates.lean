-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
import PathLaws.CanonicalNoise.Provider.ExistsIndependentTwoSidedBrownianCoordinates

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

theorem exists_independent_two_sided_brownian_coordinates :
    ∃ Q : Measure (ℕ → C(ℝ, ℝ)),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      ∀ n : ℕ,
        IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.exists_independent_two_sided_brownian_coordinates_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
