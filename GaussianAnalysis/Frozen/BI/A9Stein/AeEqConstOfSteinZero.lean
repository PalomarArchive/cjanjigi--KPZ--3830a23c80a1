-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem ae_eq_const_of_stein_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (hX : Integrable X P)
    (hStein : satisfies_stein_identity X m 0 P) :
    X =ᵐ[P] (fun _ => m) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.ae_eq_const_of_stein_zero_provider m hX hStein
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
