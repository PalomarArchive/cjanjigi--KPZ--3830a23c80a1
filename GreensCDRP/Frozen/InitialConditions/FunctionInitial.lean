-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.InitialConditions.Provider.FunctionInitial

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem superposition_cicm_initial_limit :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P,
        (∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
          superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (g.1 y))) < ∞ ∧
          terminalSuperposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (g.1 y))) < ∞) ∧
        ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T → ∀ f : ↥cicm,
          ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
              cicmDistance f g < δ → s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
              t - s < δ → x ∈ Set.Icc (-K) K → β ∈ Set.Icc (-B) B →
              |(terminalSuperposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε ∧
              |(superposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.superposition_cicm_initial_limit
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
