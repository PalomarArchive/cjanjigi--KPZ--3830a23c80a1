module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Noise.FiltrationCompatible

/-!
# Natural noise filtration compatibility

Compatibility of the right-continuous natural filtration with white noise (`app:mild`).
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

/-- Compatibility of the right-continuous natural filtration with white noise (`app:mild`). -/
theorem isNoiseCompatible_noiseFiltration :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s) :=
  by exact isNoiseCompatible_noiseFiltration_of_isWhiteNoise

end GreensCDRP.Provider

end
