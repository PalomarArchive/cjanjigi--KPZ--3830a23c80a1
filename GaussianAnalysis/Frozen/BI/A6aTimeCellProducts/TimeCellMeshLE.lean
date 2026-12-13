module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section



namespace GaussianAnalysis

def TimeCellMeshLE {m : ℕ} (C : Fin m → Set ℝ) (δ : ℝ) : Prop :=
  ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, |u - v| ≤ δ

end GaussianAnalysis

end
