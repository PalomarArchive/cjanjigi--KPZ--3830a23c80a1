module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

def kolmogorovChentsovIndexSet (m : ℕ) (δ : ℝ) : Set (Fin (m + 2) → ℝ) :=
  {r | (∀ i : Fin m, r (Fin.castAdd 2 i) ∈ Set.Icc 0 1) ∧
    0 ≤ r (Fin.castSucc (Fin.last m)) ∧
    r (Fin.castSucc (Fin.last m)) ≤ r (Fin.castSucc (Fin.last m)) + δ ∧
    r (Fin.castSucc (Fin.last m)) + δ ≤ r (Fin.last (m + 1)) ∧
    r (Fin.last (m + 1)) ≤ 1}

end GreensCDRP

end
