module

public import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction

/-!
# CDRP Chapman–Kolmogorov identity
-/

@[expose] public section

namespace GreensCDRP.Readable

open MeasureTheory

universe u

/-- CDRP Chapman–Kolmogorov identity (`lem:ChaKol`, arXiv:2208.11255v3).
On a single event, the product of the two Green's functions is integrable and its integral
gives the Green's function from `(s, y)` to `(t, x)` for every intermediate time `r`. -/
theorem chapman_kolmogorov :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω), IsWhiteNoise P W →
    ∀ Z : NormalizedGreenField Ω, IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
        Integrable (fun z => greenFunction (Z ω) β r z t x hrt *
          greenFunction (Z ω) β s y r z hsr) ∧
        greenFunction (Z ω) β s y t x (hsr.trans hrt) =
          ∫ z : ℝ, greenFunction (Z ω) β r z t x hrt * greenFunction (Z ω) β s y r z hsr :=
  GreensCDRP.Provider.greenFunction_chapman_kolmogorov

end GreensCDRP.Readable

end
