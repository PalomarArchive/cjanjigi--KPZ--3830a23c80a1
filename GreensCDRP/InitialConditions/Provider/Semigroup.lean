module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.SuperpositionSemigroup

/-!
# Superposition semigroup

Forward and terminal solutions compose through an intermediate time (`prop:IC:semi-group`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- Forward and terminal solutions compose through an intermediate time (`prop:IC:semi-group`). -/
theorem superposition_semigroup :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
        ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
          superposition (Z ω) β s t x (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, ENNReal.ofReal
              (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
                superposition (Z ω) β s r z hsr μ) ∧
          terminalSuperposition (Z ω) β s t y (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, terminalSuperposition (Z ω) β r t z hrt μ *
              ENNReal.ofReal (heat (r - s) (z - y) *
                Z ω (⟨(s, y, r, z), hsr.le⟩, β))) :=
  by exact GreensCDRP.isRnField_superposition_semigroup

end GreensCDRP.Provider
end
