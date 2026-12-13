module

public import KPZErgodicity.Frozen.Main.EternalSolution.InvariantProfileClass
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalSolutionClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def eternal_correspondence {Ω : Type*} [MeasurableSpace Ω]
    {M : AppendixCExtension.SHEModel Ω} {B : AppendixE.WhiteNoiseBase M.probability}
    {D : SHECocycle B} (F : InvariantProfileClass D) (U : EternalSolutionClass M B) : Prop :=
  ∃ (f : InvariantProfile D) (u : EternalSolution M B),
    Quotient.mk (invariantProfileSetoid D) f = F ∧
    Quotient.mk (eternalSolutionSetoid M B) u = U ∧
    ∀ᵐ ω ∂M.probability, f.1 ω = AppendixCExtension.normalize ((u.1 ω).1 0)

end KPZErgodicity

end
