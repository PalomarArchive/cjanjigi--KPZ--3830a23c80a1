-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleRegular

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

theorem she_cocycle_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :
    (∀ ω f, sheCocyclePhi D 0 ω f = f) ∧
    (∀ t f, Measurable (fun ω => sheCocyclePhi D t ω f)) ∧
    (∀ᵐ ω ∂P,
      @Continuous (ℝ≥0 × AppendixCExtension.State) AppendixCExtension.State
        (instTopologicalSpaceProd (t₁ := inferInstance)
          (t₂ := D.1.toUniformSpace.toTopologicalSpace))
        D.1.toUniformSpace.toTopologicalSpace
        (fun p => sheCocyclePhi D p.1 ω p.2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.she_cocycle_regular_provider D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
