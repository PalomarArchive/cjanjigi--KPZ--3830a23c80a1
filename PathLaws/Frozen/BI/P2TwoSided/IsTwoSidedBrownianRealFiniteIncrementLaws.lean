-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

theorem IsTwoSidedBrownianReal.finite_increment_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B P)
    {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    let X : Ω → ι → ℝ := fun ω i => B ω (b i) - B ω (a i)
    HasGaussianLaw X P ∧
      (∀ i, Integrable (fun ω => X ω i) P ∧
        (∫ ω, X ω i ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => X ω i * X ω j) P ∧
        Integrable (fun z =>
          orientedIntervalIndicator (a i) (b i) z *
          orientedIntervalIndicator (a j) (b j) z) ∧
        (∫ ω, X ω i * X ω j ∂P) =
          ∫ z, orientedIntervalIndicator (a i) (b i) z *
            orientedIntervalIndicator (a j) (b j) z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsTwoSidedBrownianReal.finite_increment_laws_provider hB a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
