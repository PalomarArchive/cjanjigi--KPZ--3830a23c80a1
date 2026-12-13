module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

def IsGeneralizedBarycentre {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (μ : Measure M) (φ : Z → ℝ≥0∞) : Prop :=
  IsFiniteMeasure μ ∧ ∀ z : Z, Measurable (fun ψ : M => ψ.val z) ∧
    φ z = ∫⁻ ψ : M, ψ.val z ∂μ

end ExtremeDecomposition.PositiveFunctions

end
