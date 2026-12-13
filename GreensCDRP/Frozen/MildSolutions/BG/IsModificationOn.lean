module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def IsModificationOn {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (I : Set ℝ)
    (U V : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ, ∀ᵐ ω ∂P, U t x ω = V t x ω

end GreensCDRP

end
