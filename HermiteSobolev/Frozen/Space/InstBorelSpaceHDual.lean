module

public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Space.InstMeasurableSpaceHDual

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

instance instBorelSpaceHDual : BorelSpace HDual := ⟨rfl⟩

end HermiteSobolev

end

end
