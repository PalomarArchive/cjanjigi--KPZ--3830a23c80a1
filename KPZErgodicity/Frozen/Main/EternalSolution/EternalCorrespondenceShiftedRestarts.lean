-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondence
public import KPZErgodicity.Frozen.Main.EternalSolution.IsEternalRestartOn
public import KPZErgodicity.Frozen.Main.EternalSolution.ComparisonRestartTimes
public import KPZErgodicity.Main.Provider.EternalSolution.EternalCorrespondenceShiftedRestarts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem eternal_correspondence_shifted_restarts {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (u : EternalSolution M B) :
    eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) u) →
    ∀ r : ℝ, ∀ᵐ ω ∂M.probability,
      is_eternal_restart_on M B (comparisonRestartTimes r) f.1 u.1 ω ∧
      ∀ t : ℝ, AppendixCExtension.normalize ((u.1 (B.theta r ω)).1 t) =
        AppendixCExtension.normalize ((u.1 ω).1 (t + r)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.eternal_correspondence_shifted_restarts_provider M B D hD f u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
