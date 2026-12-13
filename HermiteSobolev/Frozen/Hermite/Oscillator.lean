module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.TimeDeriv
public import HermiteSobolev.Frozen.Hermite.SpaceDeriv

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

def oscillator (f : Schwartz) : Schwartz :=
  -timeDeriv (timeDeriv f) - spaceDeriv (spaceDeriv f) +
    SchwartzMap.smulLeftCLM ℝ (fun z : Plane => z.1 ^ 2 + z.2 ^ 2) f

end HermiteSobolev

end

end
