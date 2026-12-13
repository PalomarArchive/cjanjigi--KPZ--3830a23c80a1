-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.Stopped

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem stopped_brownian_disjoint_pair_cross
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P}
    {i j k l : ι} (hdisjoint : Disjoint ({i, j} : Finset ι) {k, l})
    {f g : elementaryIntegralDomain ℱ T P}
    {I₁ I₂ J₁ J₂ : Set.Iic T → Ω → ℝ}
    (hI₁ : IsContinuousBrownianIntegral hB i f I₁)
    (hI₂ : IsContinuousBrownianIntegral hB j f I₂)
    (hJ₁ : IsContinuousBrownianIntegral hB k g J₁)
    (hJ₂ : IsContinuousBrownianIntegral hB l g J₂)
    (σ τ σ' τ' : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).1 : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).1 : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => ((σ' ω).1 : WithTop ℝ≥0)))
    (hτ' : IsStoppingTime ℱ (fun ω => ((τ' ω).1 : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) (hστ' : ∀ ω, σ' ω ≤ τ' ω) :
    Integrable (fun ω =>
      ((I₁ (τ ω) ω - I₁ (σ ω) ω) - (I₂ (τ ω) ω - I₂ (σ ω) ω)) *
      ((J₁ (τ' ω) ω - J₁ (σ' ω) ω) - (J₂ (τ' ω) ω - J₂ (σ' ω) ω))) P ∧
      (∫ ω,
        ((I₁ (τ ω) ω - I₁ (σ ω) ω) - (I₂ (τ ω) ω - I₂ (σ ω) ω)) *
        ((J₁ (τ' ω) ω - J₁ (σ' ω) ω) - (J₂ (τ' ω) ω - J₂ (σ' ω) ω))
        ∂P) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.stopped_brownian_disjoint_pair_cross_provider hdisjoint hI₁ hI₂ hJ₁ hJ₂ σ τ σ' τ' hσ hτ hσ' hτ' hστ hστ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
