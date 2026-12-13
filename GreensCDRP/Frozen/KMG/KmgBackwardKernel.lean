module

public import GreensCDRP.Frozen.KMG.HasFinitePositiveBackwardBoundaryValues

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgBackwardKernel (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (μ : ↥icm)
    (_hdom : HasFinitePositiveBackwardBoundaryValues z β s r t hsr hrt μ) (x w : ℝ) : ℝ :=
  greenFunction z β r w t x hrt * (superposition z β s r w hsr μ.1).toReal /
    (superposition z β s t x (hsr.trans hrt) μ.1).toReal

end GreensCDRP

end
