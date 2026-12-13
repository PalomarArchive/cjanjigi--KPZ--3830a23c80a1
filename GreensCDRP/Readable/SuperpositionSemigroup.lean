module

public import GreensCDRP.InitialConditions.Provider.Semigroup
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction

/-!
# CDRP superposition semigroup
-/

@[expose] public section

namespace GreensCDRP.Readable

open MeasureTheory
open scoped ENNReal

universe u

/-- CDRP superposition semigroup (part (v) of `prop:IC`,
    arXiv:2208.11255v3). The forward
and backward superpositions compose with the Green's function at every intermediate time.
Both identities hold in `[0, ∞]` on one event for all positive locally finite Borel measures
`μ` and all parameters. -/
theorem superposition_semigroup :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω), IsWhiteNoise P W →
    ∀ Z : NormalizedGreenField Ω, IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
        ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
          superposition (Z ω) β s t x (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, ENNReal.ofReal (greenFunction (Z ω) β r z t x hrt) *
              superposition (Z ω) β s r z hsr μ) ∧
          terminalSuperposition (Z ω) β s t y (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, terminalSuperposition (Z ω) β r t z hrt μ *
              ENNReal.ofReal (greenFunction (Z ω) β s y r z hsr)) :=
  GreensCDRP.Provider.superposition_semigroup

end GreensCDRP.Readable

end
