module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ProcessPath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.TransitionKernels
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.RestrictFuture
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsFutureLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def markovLaws {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) :
    Set (ProbabilityMeasure (ProcessPath E)) :=
  {P | ∀ s : S, ∃ Q : E s → ProbabilityMeasure (FuturePath E s),
    (∀ x, IsFutureLaw p s x (Q x)) ∧
    ∀ A : Set (FuturePath E s), MeasurableSet A →
      Integrable ((restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ))) (P : Measure _) ∧
      (P : Measure _)[(restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ)) | pastLE E s]
        =ᵐ[(P : Measure _)] fun ω => ((Q (ω s) : Measure _) A).toReal}

end ExtremeDecomposition

end
