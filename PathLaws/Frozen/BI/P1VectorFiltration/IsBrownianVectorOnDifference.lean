-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem IsBrownianVectorOn.difference {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (i j : ι) (hij : i ≠ j) :
    IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (brownianCoordinateDifference B i j) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.difference_provider hB i j hij
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
