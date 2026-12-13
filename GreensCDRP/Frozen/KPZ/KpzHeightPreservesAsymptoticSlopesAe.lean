-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.AsymptoticSlopeClass
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.KPZ.Provider.SlopeConservation

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem kpz_height_preserves_asymptotic_slopes_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ lp lm β : ℝ, ∀ f : ℝ → ℝ, f ∈ asymptoticSlopeClass lm lp →
        ∀ (s t : ℝ) (h : s < t),
          (∀ x : ℝ,
            0 < superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) ∧
            superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) < ∞ ∧
            0 < terminalSuperposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) ∧
            terminalSuperposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) < ∞) ∧
          (fun x => Real.log ((superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y))))).toReal)) ∈
            asymptoticSlopeClass lm lp ∧
          (fun y => Real.log ((terminalSuperposition (Z ω) β s t y h
            (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))))).toReal)) ∈
            asymptoticSlopeClass lm lp :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kpz_height_preserves_asymptotic_slopes_ae
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
