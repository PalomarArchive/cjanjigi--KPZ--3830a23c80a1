-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Ito

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem ito_stopping_endpoints
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.1] (A u))
    (F : C12Function ι T) (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    let X := fun u ω => B u ω + A u ω
    ∃ I : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        F.toFun ((τ ω).1 : ℝ) (X (τ ω) ω) -
          F.toFun ((σ ω).1 : ℝ) (X (σ ω) ω) =
            (∑ i, (I i (τ ω) ω - I i (σ ω) ω)) +
            (∫ᵛ v in Set.Ioc (σ ω) (τ ω), F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc (σ ω) (τ ω), F.generator a v (X v ω)
              ∂occupationTimeMeasure T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.ito_stopping_endpoints_provider hB A hA hAadapted F σ τ hσ hτ hστ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
