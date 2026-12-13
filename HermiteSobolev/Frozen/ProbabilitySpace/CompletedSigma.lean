module

public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

@[instance_reducible] def completedSigma (μ : Measure HDual) : MeasurableSpace HDual :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace HDual μ))

end HermiteSobolev

end

end
