-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem brownianVector_strongMarkov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.1 w) P)
    (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) :
    HasLaw (fun w => brownianVectorIncrementPathOn L (τ w) w)
      (P.map (brownianVectorPathOn L)) P ∧
    Indep hτ.measurableSpace
      (MeasurableSpace.comap
        (fun w => brownianVectorIncrementPathOn L (τ w) w)
        (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ)))) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianVector_strongMarkov_provider P a T L hB τ hτ hcap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
