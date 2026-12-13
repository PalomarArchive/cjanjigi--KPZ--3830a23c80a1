module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The graph law `(id,f)_*ℙ` of `lm:attr2`; its map is explicitly required to be measurable. -/
noncomputable def graphLaw {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] (𝔓 : Measure Ω) (f : Ω → X) (_hf : Measurable f) :
    Measure (Ω × X) :=
  𝔓.map (fun ω => (ω, f ω))

end KPZErgodicity.AppendixE

end
