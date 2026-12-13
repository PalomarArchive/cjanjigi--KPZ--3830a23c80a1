module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovIndexSet

@[expose] public section

namespace GreensCDRP

def kolmogorovChentsovDyadicSet (m : ℕ) (δ : ℝ) : Set (Fin (m + 2) → ℝ) :=
  ⋃ n : ℕ, {r | ∃ k : Fin (m + 2) → ℕ, (∀ i, k i ≤ 2 ^ n) ∧
    r = (fun i => (k i : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) ∧ r ∈ kolmogorovChentsovIndexSet m δ}

end GreensCDRP

end
