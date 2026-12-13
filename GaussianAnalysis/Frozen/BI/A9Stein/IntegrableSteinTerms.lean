-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem integrable_stein_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (hX : Integrable X P)
    {F : ℝ → ℝ} (hF : is_bounded_c1 F) :
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
      Integrable (fun ω => deriv F (X ω)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integrable_stein_terms_provider m hX hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
