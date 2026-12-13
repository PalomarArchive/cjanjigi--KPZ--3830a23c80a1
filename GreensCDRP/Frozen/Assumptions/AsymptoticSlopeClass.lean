module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

def asymptoticSlopeClass (lm lp : ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable f ∧ (∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Set.Icc (-R) R, |f x| ≤ C) ∧
    Tendsto (fun x => f x / x) atBot (𝓝 lm) ∧
    Tendsto (fun x => f x / x) atTop (𝓝 lp)}

end GreensCDRP

end
