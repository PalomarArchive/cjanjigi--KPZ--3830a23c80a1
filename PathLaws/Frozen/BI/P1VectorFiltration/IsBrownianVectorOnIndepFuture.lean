-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem IsBrownianVectorOn.indep_future {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s : Set.Iic T) :
    Indep
      (MeasurableSpace.comap
        (brownianVectorFutureIncrements B s)
        (inferInstance :
          MeasurableSpace (Set.Icc s.1 T → EuclideanSpace ℝ ι)))
      (ℱ s.1) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.indep_future_provider hB s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
