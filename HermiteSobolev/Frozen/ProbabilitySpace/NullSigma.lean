module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

@[instance_reducible] def nullSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

end HermiteSobolev

end

end
