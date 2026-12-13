-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem IsTwoSidedBrownianReal.finite_dimensional_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P)
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (x i)) P ∧
      (∀ i, Integrable (fun ω => B ω (x i)) P ∧
        (∫ ω, B ω (x i) ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => B ω (x i) * B ω (x j)) P ∧
        (∫ ω, B ω (x i) * B ω (x j) ∂P) =
          twoSidedBrownianCovariance (x i) (x j) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsTwoSidedBrownianReal.finite_dimensional_laws_provider hB x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
