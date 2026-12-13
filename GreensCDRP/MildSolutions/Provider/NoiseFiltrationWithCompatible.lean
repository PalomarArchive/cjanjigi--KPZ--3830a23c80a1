module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltrationWith
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import GreensCDRP.Noise.FiltrationWithCompatible

/-!
# Enlarged noise filtration compatibility

Compatibility with a random initial datum under the corrected joint independence hypothesis E6
(`app:mild`).
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory ProbabilityTheory

universe u v

/-- Compatibility with a random initial datum under the corrected joint independence hypothesis E6
(`app:mild`). -/
theorem isNoiseCompatible_noiseFiltrationWith :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (E : Type v) [MeasurableSpace E] (X : Ω → E) (s : ℝ), Measurable X →
      Indep (MeasurableSpace.comap X inferInstance ⊔
          noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s))
        (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P →
      IsNoiseCompatible P W s (noiseFiltrationWith P W X s) :=
  by exact isNoiseCompatible_noiseFiltrationWith_of_indep

end GreensCDRP.Provider

end
