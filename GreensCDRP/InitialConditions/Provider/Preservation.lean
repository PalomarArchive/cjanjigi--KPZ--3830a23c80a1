module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.InitialConditions.PreservationICM

/-!
# Preservation of admissible measures

Forward and terminal superposition preserve admissibility (`prop:IC:ICMpres`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- Forward and terminal superposition preserve admissibility (`prop:IC:ICMpres`). -/
theorem superposition_withDensity_mem_icm :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
        ∀ (s t β : ℝ) (h : s < t),
          volume.withDensity (fun x => superposition (Z ω) β s t x h μ) ∈ icm ∧
          volume.withDensity (fun y => terminalSuperposition (Z ω) β s t y h ζ) ∈ icm :=
  by exact GreensCDRP.isRnField_superposition_withDensity_mem_icm

end GreensCDRP.Provider
end
