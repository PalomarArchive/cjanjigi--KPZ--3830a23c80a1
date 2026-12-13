module

public import HermiteSobolev.Frozen.Space.HDual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

instance instMeasurableSpaceHDual : MeasurableSpace HDual := borel HDual

end HermiteSobolev

end

end
