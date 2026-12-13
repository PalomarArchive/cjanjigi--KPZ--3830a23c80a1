-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem integral_weight_mul_eq_zero_of_firstMeetingSwap (T : ℝ≥0)
    (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ)
    (weight F : (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (hweight : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      weight (firstMeetingSwap T w) = weight w)
    (hF : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      F (firstMeetingSwap T w) = -F w)
    (hInt : Integrable (fun w => weight w * F w)
      (P.map (translatedVectorPathOn T x))) :
    Integrable (fun w => weight w * F w) (P.map (translatedVectorPathOn T x)) ∧
      (∫ w, weight w * F w ∂P.map (translatedVectorPathOn T x)) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_weight_mul_eq_zero_of_firstMeetingSwap_provider T P hB x weight F hweight hF hInt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
