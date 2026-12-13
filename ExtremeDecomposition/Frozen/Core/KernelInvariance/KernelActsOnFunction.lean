module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def KernelActsOnFunction {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (f Qf : Ω → ℝ) : Prop :=
  ∀ ω : Ω, Integrable f (Q.val ω) ∧ Qf ω = ∫ ω', f ω' ∂(Q.val ω)

end ExtremeDecomposition

end
