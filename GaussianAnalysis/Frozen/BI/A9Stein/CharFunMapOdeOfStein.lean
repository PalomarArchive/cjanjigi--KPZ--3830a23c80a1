-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem charFun_map_ode_of_stein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (m : ℝ) (v : ℝ≥0) (hX : Integrable X P)
    (hStein : satisfies_stein_identity X m v P) :
    charFun (P.map X) 0 = 1 ∧
      ∀ a : ℝ,
        Integrable
          (fun ω => (X ω : ℂ) *
            Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I)) P ∧
        HasDerivAt (charFun (P.map X))
          (Complex.I *
            ∫ ω, (X ω : ℂ) *
              Complex.exp (((a * X ω : ℝ) : ℂ) * Complex.I) ∂P) a ∧
        HasDerivAt (charFun (P.map X))
          (((m : ℂ) * Complex.I -
              ((v : ℝ) : ℂ) * (a : ℂ)) *
            charFun (P.map X) a) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.charFun_map_ode_of_stein_provider m v hX hStein
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
