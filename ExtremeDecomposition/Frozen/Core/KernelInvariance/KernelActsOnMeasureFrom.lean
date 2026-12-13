module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def KernelActsOnMeasureFrom {Ω : Type*} [m : MeasurableSpace Ω]
    (m' : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (P : @ProbabilityMeasure Ω m') (PQ : @ProbabilityMeasure Ω m) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m] A →
    @Measurable Ω ℝ≥0∞ m' inferInstance (fun ω => Q.val ω A) ∧
      (PQ : @Measure Ω m) A = ∫⁻ ω, Q.val ω A ∂(P : @Measure Ω m')

end ExtremeDecomposition

end
