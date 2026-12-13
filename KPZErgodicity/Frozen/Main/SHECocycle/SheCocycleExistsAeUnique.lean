-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocycleAeEq
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleExistsAeUnique

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

theorem she_cocycle_exists_ae_unique {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) :
    ∃ (B : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle B),
      is_she_cocycle M B D ∧
      ∀ E : SHECocycle B, is_she_cocycle M B E → she_cocycle_ae_eq D E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.she_cocycle_exists_ae_unique_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
