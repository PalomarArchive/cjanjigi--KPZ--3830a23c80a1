-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.External.Provider.MultipleWienerIntegralExists

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem exists_isMultipleWienerIntegral :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ k : ℕ, ∃ I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      IsMultipleWienerIntegral P W k I :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.exists_isMultipleWienerIntegral
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
