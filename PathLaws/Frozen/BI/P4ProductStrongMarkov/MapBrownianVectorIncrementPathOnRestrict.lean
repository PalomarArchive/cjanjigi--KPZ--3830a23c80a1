-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem map_brownianVectorIncrementPathOn_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.1 w) P)
    (r : ℝ≥0) (hr : r ≤ T) (E : Set (ι → C(ℝ≥0, ℝ)))
    (hE : MeasurableSet[brownianVectorNaturalFiltration (ι := ι) r] E) :
    (P.restrict E).map (brownianVectorIncrementPathOn L r) =
      (P E) • P.map (brownianVectorPathOn L) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_brownianVectorIncrementPathOn_restrict_provider P a T L hB r hr E hE
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
