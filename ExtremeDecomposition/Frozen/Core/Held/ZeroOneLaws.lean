module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def zeroOneLaws {Ω : Type*} [m : MeasurableSpace Ω] : Set (ProbabilityMeasure Ω) :=
  {P | @IsTrivialOn Ω m P m}

end ExtremeDecomposition

end
