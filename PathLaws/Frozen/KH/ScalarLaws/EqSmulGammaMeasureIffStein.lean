-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.SatisfiesGammaSteinIdentity
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PathLaws

theorem eq_smul_gammaMeasure_iff_stein
    (ν : Measure ℝ) [IsFiniteMeasure ν] (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hpos : ∀ᵐ g ∂ν, 0 < g) :
    ν = ν univ • gammaMeasure a r ↔ satisfies_gamma_stein_identity ν a r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.eq_smul_gammaMeasure_iff_stein_provider ν a r ha hr hpos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
