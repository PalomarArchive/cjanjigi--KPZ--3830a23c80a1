-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.condExp_centered_increment_product_sq
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i j : ι) :
    let Z := fun ω => (B t ω i - B s ω i) * (B t ω j - B s ω j) -
      a i j * ((t.1 : ℝ) - (s.1 : ℝ))
    Integrable Z P ∧ Integrable (fun ω => (Z ω) ^ 2) P ∧
      P[Z | ℱ s.1] =ᵐ[P] (fun _ => 0) ∧
      P[(fun ω => (Z ω) ^ 2) | ℱ s.1] =ᵐ[P]
        (fun _ => (a i i * a j j + (a i j) ^ 2) *
          ((t.1 : ℝ) - (s.1 : ℝ)) ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.condExp_centered_increment_product_sq_provider hB s t hst i j
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
