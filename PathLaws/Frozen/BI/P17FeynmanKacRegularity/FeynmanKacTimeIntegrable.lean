-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacRegularity.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_time_integrable {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) :
    Integrable (fun u : Iic q => D.potential (x + brownianVectorEval u.1 w))
      (occupationTimeMeasure q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_time_integrable_provider D q x w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
