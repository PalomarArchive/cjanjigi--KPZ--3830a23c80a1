-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.ProductStrongMarkov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace PathLaws

theorem brownianProduct_strongMarkov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun u w => w u) (W i).toMeasure)
    (T L : ℝ≥0) (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) :
    HasLaw (fun w => brownianVectorIncrementPathOn L (τ w) w)
      ((Measure.pi (fun i => (W i).toMeasure)).map (brownianVectorPathOn L))
      (Measure.pi (fun i => (W i).toMeasure)) ∧
    Indep hτ.measurableSpace
      (MeasurableSpace.comap
        (fun w => brownianVectorIncrementPathOn L (τ w) w)
        (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ))))
      (Measure.pi (fun i => (W i).toMeasure)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianProduct_strongMarkov_provider W hW T L τ hτ hcap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
