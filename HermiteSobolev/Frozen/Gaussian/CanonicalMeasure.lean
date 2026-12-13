module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.IsCanonicalLaw
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

abbrev CanonicalMeasure (ι : Inclusion) := {μ : Measure HDual // IsCanonicalLaw ι μ}

end HermiteSobolev

end

end
