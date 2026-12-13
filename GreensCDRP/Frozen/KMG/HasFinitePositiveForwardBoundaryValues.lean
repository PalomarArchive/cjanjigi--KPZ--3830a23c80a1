module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.ICM

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def HasFinitePositiveForwardBoundaryValues (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (ζ : ↥icm) : Prop :=
  (∀ w : ℝ, 0 < terminalSuperposition z β r t w hrt ζ.1 ∧
    terminalSuperposition z β r t w hrt ζ.1 < ∞) ∧
  ∀ y : ℝ, 0 < terminalSuperposition z β s t y (hsr.trans hrt) ζ.1 ∧
    terminalSuperposition z β s t y (hsr.trans hrt) ζ.1 < ∞

end GreensCDRP

end
