module

public import KPZErgodicity.Frozen.Main.EternalSolution.InvariantProfile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def invariantProfileSetoid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) : Setoid (InvariantProfile D) where
  r f g := f.1 =ᵐ[P] g.1
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

end KPZErgodicity

end
