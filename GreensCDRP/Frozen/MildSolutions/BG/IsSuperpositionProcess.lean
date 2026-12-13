module

public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def IsSuperpositionProcess {Ω : Type u} (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s : ℝ)
    (X₀ : Ω → C(ℝ, ℝ)) (V : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
    V t x ω = (superposition (Z ω) β s t x h (initialDensityMeasure (X₀ ω))).toReal

end GreensCDRP

end
