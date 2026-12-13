module

public import GreensCDRP.Frozen.KMG.GreenDeterminant
public import GreensCDRP.Frozen.Assumptions.WeylChamber

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def HasStrictlyTotallyPositiveGreenFunction (z : NormalizedGreenFunction) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (s t : ℝ) (h : s < t) (β : ℝ) (x y : Fin n → ℝ),
    x ∈ weylChamber n → y ∈ weylChamber n → 0 < greenDeterminant z β s t h y x

end GreensCDRP

end
