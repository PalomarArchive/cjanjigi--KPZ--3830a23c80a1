-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem isTwoSidedBrownianReal_iff_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)} :
    IsTwoSidedBrownianReal B P ↔
      IsGaussianProcess (fun x ω => B ω x) P ∧
        (∀ x, Integrable (fun ω => B ω x) P ∧
          (∫ ω, B ω x ∂P) = 0) ∧
        ∀ x y,
          Integrable (fun ω => B ω x * B ω y) P ∧
          (∫ ω, B ω x * B ω y ∂P) =
            twoSidedBrownianCovariance x y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isTwoSidedBrownianReal_iff_gaussian_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
