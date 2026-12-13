-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghLocalFluctuationEvent
public import KPZErgodicity.Main.Provider.CGHLocalRegularity.CghLocalRegularity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

theorem cgh_local_regularity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ε : Set.Ioc (0 : ℝ) 1) (t : Set.Ioi (0 : ℝ)) (s : ℝ≥0),
        4 ≤ (s : ℝ) → ∀ x : ℝ,
          P (cghLocalFluctuationEvent Z t ε s x) ≤
            ENNReal.ofReal (c₁ * Real.exp (-c₂ * (s : ℝ) ^ 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.cgh_local_regularity_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
