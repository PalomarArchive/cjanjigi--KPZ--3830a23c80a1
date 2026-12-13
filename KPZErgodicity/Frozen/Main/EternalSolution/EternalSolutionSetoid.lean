module

public import KPZErgodicity.Frozen.Main.EternalSolution.EternalSolution

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def eternalSolutionSetoid {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability) :
    Setoid (EternalSolution M B) where
  r u v := u.1 =ᵐ[M.probability] v.1
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

end KPZErgodicity

end
