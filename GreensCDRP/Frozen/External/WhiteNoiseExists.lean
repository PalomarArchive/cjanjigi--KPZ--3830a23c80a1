-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.External.Provider.WhiteNoiseExists

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem exists_isWhiteNoise :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsWhiteNoise P W :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.exists_isWhiteNoise
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
