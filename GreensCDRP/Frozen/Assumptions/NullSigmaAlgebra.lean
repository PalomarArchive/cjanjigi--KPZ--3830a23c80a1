module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

namespace GreensCDRP

open MeasureTheory

@[instance_reducible]
def nullSigmaAlgebra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

end GreensCDRP

end
