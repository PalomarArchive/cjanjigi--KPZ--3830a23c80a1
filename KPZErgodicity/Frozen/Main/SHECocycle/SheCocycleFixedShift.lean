-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleFixedShift

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

theorem she_cocycle_fixed_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :
    ∀ s : ℝ≥0, ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), s ≤ t →
      ∀ f : AppendixCExtension.State,
        sheCocyclePhi D (t - s) (B.theta (s : ℝ) ω) (sheCocyclePhi D s ω f) =
          sheCocyclePhi D t ω f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.she_cocycle_fixed_shift_provider D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
