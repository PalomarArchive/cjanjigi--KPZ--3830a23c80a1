module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.RnFieldShear

/-! Proof of the frozen theorem in `GreensCDRP.Frozen.Symmetry.NormalizedGreenFieldTerminalShiftOfShear`. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem normalizedGreenField_terminal_shift_of_shear :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s t z : ℝ) (h : s < t) (θ : Ω → Ω), MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun s (z / (t - s)) (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P, ∀ x y β : ℝ,
        Z (θ ω) (⟨(s, y, t, x + z), h.le⟩, β) =
          Z ω (⟨(s, y, t, x), h.le⟩, β) :=
  by
    intro Ω _ P _ W hW Z hZ s t z h θ hθ hact
    have hne := ne_of_gt (sub_pos.mpr h)
    filter_upwards [rnField_shear_normalized_ae hW hZ s (z / (t - s)) hθ hact] with ω hω
    intro x y β
    simpa only [sub_self, mul_zero, add_zero, div_mul_cancel₀ z hne] using hω s y t x β h.le

end GreensCDRP.Provider

end
