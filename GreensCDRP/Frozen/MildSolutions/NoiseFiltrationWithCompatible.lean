-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltrationWith
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import GreensCDRP.MildSolutions.Provider.NoiseFiltrationWithCompatible

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

universe u v

theorem isNoiseCompatible_noiseFiltrationWith :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (E : Type v) [MeasurableSpace E] (X : Ω → E) (s : ℝ), Measurable X →
      Indep (MeasurableSpace.comap X inferInstance ⊔
          noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s))
        (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P →
      IsNoiseCompatible P W s (noiseFiltrationWith P W X s) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.isNoiseCompatible_noiseFiltrationWith
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
