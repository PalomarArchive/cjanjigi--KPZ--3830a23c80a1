-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem greenFunction_chapman_kolmogorov :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
        Integrable (fun z =>
          (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
          (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) ∧
        heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
          ∫ z : ℝ,
            (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
            (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.greenFunction_chapman_kolmogorov
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
