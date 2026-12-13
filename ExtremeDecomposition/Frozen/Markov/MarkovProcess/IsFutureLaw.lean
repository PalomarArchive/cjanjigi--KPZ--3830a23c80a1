module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.List.Chain
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.CylinderKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsFutureLaw {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) (s : S) (x : E s)
    (Q : ProbabilityMeasure (FuturePath E s)) : Prop :=
  ∀ (ts : List S) (ht : (s :: ts).IsChain (· < ·))
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t)),
    (Q : Measure (FuturePath E s)) {y | ∀ t : Set.Ioi s, t.val ∈ ts → y t ∈ A t.val} =
      cylinderKernel p A hA s ts ht x Set.univ

end ExtremeDecomposition

end
