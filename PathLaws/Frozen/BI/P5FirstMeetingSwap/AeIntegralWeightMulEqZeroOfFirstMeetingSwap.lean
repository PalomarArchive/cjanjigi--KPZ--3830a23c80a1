-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem ae_integral_weight_mul_eq_zero_of_firstMeetingSwap
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (T : ℝ≥0) (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ)
    (weight : Ω → (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (F : (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (hweight : ∀ᵐ ω ∂ν, ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      weight ω (firstMeetingSwap T w) = weight ω w)
    (hF : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      F (firstMeetingSwap T w) = -F w)
    (hInt : Integrable (fun p => weight p.1 p.2 * F p.2)
      (ν.prod (P.map (translatedVectorPathOn T x)))) :
    ∀ᵐ ω ∂ν,
      Integrable (fun w => weight ω w * F w) (P.map (translatedVectorPathOn T x)) ∧
        (∫ w, weight ω w * F w ∂P.map (translatedVectorPathOn T x)) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.ae_integral_weight_mul_eq_zero_of_firstMeetingSwap_provider ν T P hB x weight F hweight hF hInt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
