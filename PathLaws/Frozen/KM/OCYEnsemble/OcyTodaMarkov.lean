-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.WhittakerValue
public import PathLaws.Frozen.KM.OCYEnsemble.IsConservativeTransitionSemigroup
public import PathLaws.Frozen.KM.OCYEnsemble.HasTransitionKernels
public import PathLaws.Frozen.KM.OCYEnsemble.HasTodaGenerator
public import PathLaws.Provider.KM.OCYEnsemble.OcyTodaMarkov

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

theorem ocy_toda_markov (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    ∃ (ψ : TodaState N → ℝ) (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)),
      (∀ x, whittaker_value N x (ψ x)) ∧ ContDiff ℝ ∞ ψ ∧
      is_conservative_transition_semigroup N K ∧
      has_transition_kernels N T W K ∧ has_toda_generator N ψ K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.ocy_toda_markov_provider N T W hW
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
