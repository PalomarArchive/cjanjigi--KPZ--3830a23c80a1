module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

universe u

namespace PathLaws.Monotone

noncomputable def meshIncrementCount {Ω : Type u} (X : ℝ → Ω → ℝ)
    (n : ℕ+) (ε : ℝ) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (n : ℕ) =>
    ε < X (((i.1 + 1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ω -
      X ((i.1 : ℝ) / ((n : ℕ) : ℝ)) ω)).card

end PathLaws.Monotone

end
