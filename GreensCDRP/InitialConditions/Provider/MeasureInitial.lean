module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.InitialConditions.ICMInitialLimit

/-!
# Measure initial limits

Solutions approach admissible initial measures in the measure topology (`prop:IC:musat`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- Solutions approach admissible initial measures in the measure topology (`prop:IC:musat`). -/
theorem measureToMeasurePartitionFunction_icm_initial_limit :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∀ μ : ↥icm,
        ∀ f : ℝ → ℝ, Continuous f →
          (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
            ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) →
          Integrable f μ.1 ∧
          (∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
            let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
            measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν < ∞ ∧
            measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1 < ∞) ∧
          ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
            ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
                icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
                s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T → t - s < δ →
                β ∈ Set.Icc (-B) B →
                let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
                |(measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν).toReal - (∫ y, f y ∂μ.1)| < ε ∧
                |(measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1).toReal - (∫ x, f x ∂μ.1)| < ε :=
  by exact GreensCDRP.isRnField_measurePartition_icm_initial_limit

end GreensCDRP.Provider
end
