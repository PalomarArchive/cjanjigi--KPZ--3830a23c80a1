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

import GreensCDRP.KPZ.HeightContinuity

/-!
# Provider for HeightContinuity

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory
open scoped ENNReal

universe u

/-- `cor:KPZ`: the Hopf–Cole height evolution is almost surely jointly continuous. -/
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
  by exact KPZ.kpz_height_continuous_ae

end GreensCDRP.Provider
end
