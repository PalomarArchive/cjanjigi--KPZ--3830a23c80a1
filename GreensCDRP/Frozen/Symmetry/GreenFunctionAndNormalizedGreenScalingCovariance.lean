-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Dilation
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.Provider.RnDilation

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_scaling_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (l : ℝ) (θ : Ω → Ω), 0 < l → MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] dilationFun (l ^ 2) l (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(l ^ 2 * s, l * y, l ^ 2 * t, l * x),
            mul_le_mul_of_nonneg_left h (sq_nonneg l)⟩, β / Real.sqrt l) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          l * (heat ((l ^ 2 * t) - (l ^ 2 * s)) ((l * x) - (l * y)) *
              Z (θ ω) (⟨(l ^ 2 * s, l * y, l ^ 2 * t, l * x),
                mul_le_mul_of_nonneg_left h.le (sq_nonneg l)⟩, β / Real.sqrt l)) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.greenFunction_and_normalizedGreen_scaling_covariance
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
