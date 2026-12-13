module

public import GreensCDRP.Frozen.KMG.HasFinitePositiveForwardBoundaryValues

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgForwardKernel (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (ζ : ↥icm)
    (_hdom : HasFinitePositiveForwardBoundaryValues z β s r t hsr hrt ζ) (y w : ℝ) : ℝ :=
  (terminalSuperposition z β r t w hrt ζ.1).toReal *
    greenFunction z β s y r w hsr /
    (terminalSuperposition z β s t y (hsr.trans hrt) ζ.1).toReal

end GreensCDRP

end
