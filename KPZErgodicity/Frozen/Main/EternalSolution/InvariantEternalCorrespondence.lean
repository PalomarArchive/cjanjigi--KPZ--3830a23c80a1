-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondence
public import KPZErgodicity.Main.Provider.EternalSolution.InvariantEternalCorrespondence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem invariant_eternal_correspondence {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D) :
    (∀ F : InvariantProfileClass D, ∃! U : EternalSolutionClass M B,
      eternal_correspondence F U) ∧
    (∀ U : EternalSolutionClass M B, ∃! F : InvariantProfileClass D,
      eternal_correspondence F U) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.invariant_eternal_correspondence_provider M B D hD
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
