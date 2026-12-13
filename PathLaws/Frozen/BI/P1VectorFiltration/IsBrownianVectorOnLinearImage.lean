-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem IsBrownianVectorOn.linear_image {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hB : IsBrownianVectorOn ℱ a T B P)
    (L : Matrix κ ι ℝ) :
    IsBrownianVectorOn ℱ (L * a * L.transpose) T
      (fun u ω =>
        WithLp.toLp 2
          (L.mulVec (fun i => B u ω i))) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.linear_image_provider hB L
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
