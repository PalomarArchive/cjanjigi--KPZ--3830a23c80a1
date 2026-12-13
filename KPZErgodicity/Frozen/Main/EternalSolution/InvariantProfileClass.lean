module

public import KPZErgodicity.Frozen.Main.EternalSolution.InvariantProfileSetoid

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

abbrev InvariantProfileClass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :=
  Quotient (invariantProfileSetoid D)

end KPZErgodicity

end
