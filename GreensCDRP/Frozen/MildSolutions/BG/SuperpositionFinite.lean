module

public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def SuperpositionFinite (Z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s : ℝ) (X₀ : C(ℝ, ℝ)) : Prop :=
  ∀ (t : ℝ) (h : s < t) (x : ℝ),
    superposition Z β s t x h (initialDensityMeasure X₀) < ⊤

end GreensCDRP

end
