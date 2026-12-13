-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.Provider.RnReflection

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_reflection_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ θ₁ θ₂ : Ω → Ω, MeasurePreserving θ₁ P P →
      MeasurePreserving θ₂ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] timeReflectionFun (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ₁ ω)) =ᵐ[P] W g) →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ₂ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ₁ ω) (⟨(-t, x, -s, y), neg_le_neg h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β) ∧
          Z (θ₂ ω) (⟨(s, -y, t, -x), h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          heat ((-s) - (-t)) (y - x) *
            Z (θ₁ ω) (⟨(-t, x, -s, y), neg_le_neg h.le⟩, β) =
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) ∧
          heat (t - s) ((-x) - (-y)) *
            Z (θ₂ ω) (⟨(s, -y, t, -x), h.le⟩, β) =
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.greenFunction_and_normalizedGreen_reflection_covariance
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
