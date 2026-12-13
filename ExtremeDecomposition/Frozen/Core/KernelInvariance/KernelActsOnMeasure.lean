module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def KernelActsOnMeasure {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (P PQ : @ProbabilityMeasure Ω m) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m] A → Measurable (fun ω => Q.val ω A) ∧
    (PQ : @Measure Ω m) A = ∫⁻ ω, Q.val ω A ∂(P : @Measure Ω m)

end ExtremeDecomposition

end
