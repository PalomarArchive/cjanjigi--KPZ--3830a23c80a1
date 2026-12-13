-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.Provider.RnShear

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_shear_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (r ν : ℝ) (θ : Ω → Ω), MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun r ν (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(s, y + ν * (s - r), t, x + ν * (t - r)), h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          Real.exp (ν * (x - y) + ν ^ 2 * (t - s) / 2) *
            (heat (t - s) ((x + ν * (t - r)) - (y + ν * (s - r))) *
              Z (θ ω) (⟨(s, y + ν * (s - r), t, x + ν * (t - r)), h.le⟩, β)) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.greenFunction_and_normalizedGreen_shear_covariance
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
