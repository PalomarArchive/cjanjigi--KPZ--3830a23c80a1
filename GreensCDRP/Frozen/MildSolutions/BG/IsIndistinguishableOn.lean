module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def IsIndistinguishableOn {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (I : Set ℝ)
    (U V : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ∈ I, ∀ x : ℝ, U t x ω = V t x ω

end GreensCDRP

end
