module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBasePastField

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Markovianity of a graph is past measurability, as in `lm:attr2.iii`. -/
def is_markovian_graph
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (B : WhiteNoiseBase 𝔓) (f : Ω → X) : Prop :=
  Measurable[B.pastField] f

end KPZErgodicity.AppendixE

end
