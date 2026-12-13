-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondence
public import KPZErgodicity.Frozen.Main.EternalSolution.IsEternalRestartOn
public import KPZErgodicity.Frozen.Main.EternalSolution.RationalRestartTimes
public import KPZErgodicity.Main.Provider.EternalSolution.EternalCorrespondenceFormula

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem eternal_correspondence_formula {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (u : EternalSolution M B) :
    eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) u) →
    (∀ᵐ ω ∂M.probability, is_eternal_restart_on M B rationalRestartTimes f.1 u.1 ω) ∧
    (∀ᵐ ω ∂M.probability, f.1 ω = AppendixCExtension.normalize ((u.1 ω).1 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.eternal_correspondence_formula_provider M B D hD f u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
