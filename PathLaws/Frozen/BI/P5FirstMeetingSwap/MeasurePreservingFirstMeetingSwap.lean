-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem measurePreserving_firstMeetingSwap (T : ℝ≥0)
    (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ) :
    MeasurePreserving (firstMeetingSwap T)
      (P.map (translatedVectorPathOn T x))
      (P.map (translatedVectorPathOn T x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurePreserving_firstMeetingSwap_provider T P hB x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
