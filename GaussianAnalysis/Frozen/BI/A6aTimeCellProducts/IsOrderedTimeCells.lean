module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section



namespace GaussianAnalysis

def IsOrderedTimeCells {m : ℕ} (C : Fin m → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (C i)) ∧
    ∀ i j, i < j → ∀ u ∈ C i, ∀ v ∈ C j, u < v

end GaussianAnalysis

end
