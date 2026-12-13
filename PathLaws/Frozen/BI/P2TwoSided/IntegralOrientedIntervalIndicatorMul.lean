-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem integral_orientedIntervalIndicator_mul (a b c d : ℝ) :
    Integrable (fun z =>
      orientedIntervalIndicator a b z *
        orientedIntervalIndicator c d z) ∧
      (∫ z, orientedIntervalIndicator a b z *
        orientedIntervalIndicator c d z) =
        twoSidedBrownianCovariance b d -
          twoSidedBrownianCovariance b c -
          twoSidedBrownianCovariance a d +
          twoSidedBrownianCovariance a c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_orientedIntervalIndicator_mul_provider a b c d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
