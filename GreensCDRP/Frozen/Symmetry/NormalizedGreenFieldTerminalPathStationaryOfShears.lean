-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsStationaryPath
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Tactic.FunProp
import GreensCDRP.Symmetry.Provider.RnStationary

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem normalizedGreenField_terminal_path_stationary_of_shears :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s y t β : ℝ) (h : s < t) (Θ : ℝ → Ω → Ω),
      (∀ ν : ℝ, MeasurePreserving (Θ ν) P P) →
      (∀ (ν : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun s ν (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (Θ ν ω)) =ᵐ[P] W g) →
      IsStationaryPath P
        (fun ω => (⟨fun x => Z ω (⟨(s, y, t, x), h.le⟩, β),
          by fun_prop⟩ : C(ℝ, ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.normalizedGreenField_terminal_path_stationary_of_shears
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
