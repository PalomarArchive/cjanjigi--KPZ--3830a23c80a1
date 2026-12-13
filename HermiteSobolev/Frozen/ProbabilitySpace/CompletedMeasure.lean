module

public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

def completedMeasure (μ : Measure HDual) : @Measure HDual (completedSigma μ) := μ.completion

end HermiteSobolev

end

end
