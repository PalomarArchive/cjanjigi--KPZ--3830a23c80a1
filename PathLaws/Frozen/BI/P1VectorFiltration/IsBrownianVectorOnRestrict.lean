-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem IsBrownianVectorOn.restrict {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    {S : ℝ≥0} (hST : S ≤ T) :
    IsBrownianVectorOn ℱ a S
      (fun u ω => B ⟨u.1, u.2.trans hST⟩ ω) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.restrict_provider hB hST
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
