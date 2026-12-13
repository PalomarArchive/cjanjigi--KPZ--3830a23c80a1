-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem map_brownianVectorIncrementPathOn_restrict_of_finite_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.1 w) P)
    (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) (hfinite : (Set.range τ).Finite)
    (E : Set (ι → C(ℝ≥0, ℝ))) (hE : MeasurableSet[hτ.measurableSpace] E) :
    (P.restrict E).map (fun w => brownianVectorIncrementPathOn L (τ w) w) =
      (P E) • P.map (brownianVectorPathOn L) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_brownianVectorIncrementPathOn_restrict_of_finite_range_provider P a T L hB τ hτ hcap hfinite E hE
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
