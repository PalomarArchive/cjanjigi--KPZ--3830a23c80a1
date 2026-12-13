-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Ito

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem ito_complex
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.1] (A u))
    (F : ComplexC12Function ι T) :
    let X := fun u ω => B u ω + A u ω
    ∃ I J : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.re.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.im.gradient u (X u ω) (EuclideanSpace.single i 1)) (J i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.eval u (X u ω) - F.eval s (X s ω) =
            (∑ i, (((I i u ω - I i s ω : ℝ) : ℂ) +
              Complex.I * ((J i u ω - J i s ω : ℝ) : ℂ))) +
            (∫ᵛ v in Set.Ioc s u, F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℂ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc s u, F.generator a v (X v ω)
              ∂occupationTimeMeasure T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.ito_complex_provider hB A hA hAadapted F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
