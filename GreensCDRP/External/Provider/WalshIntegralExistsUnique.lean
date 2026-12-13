module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Walsh.IntegralExistsUnique

/-!
# Provider for WalshIntegralExistsUnique

The frozen statement imports this provider module.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem existsUnique_isWalshIntegral :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
      ∃! J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W s G J :=
  by exact existsUnique_isWalshIntegral_of_isNoiseCompatible

end GreensCDRP.Provider

end
