-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.QuadraticSums

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem IsBrownianVectorOn.condExp_increment_four
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i j k l : ι) :
    Integrable (fun ω =>
      (B t ω i - B s ω i) * (B t ω j - B s ω j) *
        (B t ω k - B s ω k) * (B t ω l - B s ω l)) P ∧
      P[(fun ω =>
        (B t ω i - B s ω i) * (B t ω j - B s ω j) *
          (B t ω k - B s ω k) * (B t ω l - B s ω l)) | ℱ s.1] =ᵐ[P]
        (fun _ => (a i j * a k l + a i k * a j l + a i l * a j k) *
          ((t.1 : ℝ) - (s.1 : ℝ)) ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.condExp_increment_four_provider hB s t hst i j k l
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
