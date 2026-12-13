module

public import KPZErgodicity.Main.Busemann.ShiftRatio

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped Topology

/-- The literal quotient of an eventual point-source witness has the same limit;
see `is_point_source_ratio_shift_ae` and plan step 3 (`shift-physical-quotient`). -/
theorem point_source_ratio_quotient_limit
    (g : GreensCDRP.NormalizedGreenFunction) (a b s x t y q : ℕ → ℝ)
    (hs : ∀ j, a j < s j) (ht : ∀ j, a j < t j) (c : ℝ)
    (hq : ∀ᶠ j in atTop, is_point_source_ratio g (a j) (b j) (s j) (x j)
      (t j) (y j) (q j)) (hc : Tendsto q atTop (𝓝 c)) :
    (∀ᶠ j in atTop, 0 < AppendixC.green g (a j) (b j) (s j) (x j) (hs j) ∧
      AppendixC.green g (a j) (b j) (t j) (y j) (ht j) /
        AppendixC.green g (a j) (b j) (s j) (x j) (hs j) = q j) ∧
    Tendsto (fun j => AppendixC.green g (a j) (b j) (t j) (y j) (ht j) /
      AppendixC.green g (a j) (b j) (s j) (x j) (hs j)) atTop (𝓝 c) := by
  -- Transfer the physical witness to the literal quotient.
  have heq : ∀ᶠ j in atTop, 0 < AppendixC.green g (a j) (b j) (s j) (x j) (hs j) ∧
      AppendixC.green g (a j) (b j) (t j) (y j) (ht j) /
        AppendixC.green g (a j) (b j) (s j) (x j) (hs j) = q j := by
    filter_upwards [hq] with j hj
    rcases hj with ⟨_, _, hp, hqj⟩
    exact ⟨hp, hqj.symm⟩
  -- Eventual equality transfers convergence.
  exact ⟨heq, hc.congr' (heq.mono fun _ h => h.2.symm)⟩

/-- The physical shifted quotient has the original witness limit, with the source
index used in plan step 3 (`shift-physical-quotient`); the transfer uses the
pointwise equivalence of `is_point_source_ratio_shift_ae`. -/
theorem shift_physical_quotient_limit
    (g₀ g₁ : GreensCDRP.NormalizedGreenFunction) (r z s x t y : ℝ)
    (hst : s < t) (m K : ℕ) (hr : r < (m : ℝ)) (N : ℕ → ℕ) (p : ℕ → ℚ)
    (hd : ∀ j, -((N j : ℝ) + K + 1) < s)
    (hshift : ∀ a b u v w h q,
      is_point_source_ratio g₀ a b u v w h q ↔
      is_point_source_ratio g₁ (a+r) (b+z) (u+r) (v+z) (w+r) (h+z) q)
    (q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ᶠ j in atTop,
      is_point_source_ratio g₀ (-(((N j : ℝ) + K + 1) + m))
        ((p j : ℝ) * (((N j : ℝ) + K + 1) + m))
        (s-r) (x-z) (t-r) (y-z) (q j))
    (hc : Tendsto q atTop (𝓝 c)) :
    let L : ℕ → ℝ := fun j => (N j : ℝ) + K + 1
    let a : ℕ → ℝ := fun j => -L j - ((m : ℝ)-r)
    let v : ℕ → ℝ := fun j => (p j : ℝ) * L j + (p j : ℝ) * m + z
    have hs : ∀ j, a j < s := fun j => by dsimp [a, L]; linarith [hd j]
    have ht : ∀ j, a j < t := fun j => lt_trans (hs j) hst
    (∀ j, L j + m = ((N j + K + m : ℕ) : ℝ) + 1) ∧
    (∀ j, a j < -L j ∧ -L j < s ∧ a j < t) ∧
    (∀ᶠ j in atTop, 0 < AppendixC.green g₁ (a j) (v j) s x (hs j) ∧
      AppendixC.green g₁ (a j) (v j) t y (ht j) /
        AppendixC.green g₁ (a j) (v j) s x (hs j) = q j) ∧
    Tendsto (fun j => AppendixC.green g₁ (a j) (v j) t y (ht j) /
      AppendixC.green g₁ (a j) (v j) s x (hs j)) atTop (𝓝 c) := by
  dsimp only
  constructor
  · intro j
    push_cast
    ring
  constructor
  · intro j
    constructor
    · linarith
    exact ⟨hd j, lt_trans (by linarith [hd j]) hst⟩
  -- Coordinate offsets identify the translated physical source and endpoints.
  have hw : ∀ᶠ j in atTop,
      is_point_source_ratio g₁ (-((N j : ℝ) + ↑K + 1) - (↑m-r))
        ((p j : ℝ) * ((N j : ℝ) + ↑K + 1) + (p j : ℝ) * ↑m + z)
        s x t y (q j) := by
    filter_upwards [hq] with j hj
    have h := (hshift _ _ _ _ _ _ _).mp hj
    convert h using 1 <;> ring
  -- Transfer the physical witness and its eventual convergence.
  exact point_source_ratio_quotient_limit g₁ _ _ _ _ _ _ q _ _ c hw hc

end KPZErgodicity

end
