module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.ICM

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def HasFinitePositiveBackwardBoundaryValues (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (μ : ↥icm) : Prop :=
  (∀ w : ℝ, 0 < superposition z β s r w hsr μ.1 ∧
    superposition z β s r w hsr μ.1 < ∞) ∧
  ∀ x : ℝ, 0 < superposition z β s t x (hsr.trans hrt) μ.1 ∧
    superposition z β s t x (hsr.trans hrt) μ.1 < ∞

end GreensCDRP

end
