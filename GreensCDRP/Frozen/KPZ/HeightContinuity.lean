-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CKPZ
public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Constructions
import GreensCDRP.KPZ.Provider.HeightContinuity

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem kpz_height_continuous_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P,
        (∀ (f : ↥ckpz) (s t x β : ℝ) (h : s < t),
          0 < superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) ∧
          superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) < ∞) ∧
        ∃ F : (ℝ × ↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥ckpz,
          (∀ (β : ℝ) (f : ↥ckpz) (s t : ℝ) (h : s < t),
            (F (β, f, ⟨(s, t), h.le⟩)).1 =
              (fun x => Real.log ((superposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))).toReal))) ∧
          (∀ (β : ℝ) (f : ↥ckpz) (s : ℝ), (F (β, f, ⟨(s, s), le_refl s⟩)).1 = f.1) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥ckpz ({q : ℝ × ℝ // q.1 ≤ q.2}) ckpzTopology
            inferInstance)) ckpzTopology F :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kpz_height_continuous_ae
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
