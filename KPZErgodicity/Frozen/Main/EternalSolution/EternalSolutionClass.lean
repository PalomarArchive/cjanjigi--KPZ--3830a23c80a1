module

public import KPZErgodicity.Frozen.Main.EternalSolution.EternalSolutionSetoid

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

abbrev EternalSolutionClass {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability) :=
  Quotient (eternalSolutionSetoid M B)

end KPZErgodicity

end
