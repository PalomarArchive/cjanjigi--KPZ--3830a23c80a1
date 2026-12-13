-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem IsBrownianVectorOn.disjoint_pair_differences {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B4 : Set.Iic T → Ω → EuclideanSpace ℝ (Fin 4)}
    (hB : IsBrownianVectorOn ℱ
      (1 : Matrix (Fin 4) (Fin 4) ℝ) T B4 P) :
    IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) T
      (brownianDisjointPairDifferences B4) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.IsBrownianVectorOn.disjoint_pair_differences_provider hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
