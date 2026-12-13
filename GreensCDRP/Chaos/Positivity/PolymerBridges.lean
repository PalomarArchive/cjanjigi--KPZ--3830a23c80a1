module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
import RandomWalk.Counting
import Mathlib.Tactic

/-!
# Polymer bridges visit only the polymer sites

The paper-specific part of the bridge counting (pos_F1): the polymer length `N = 2(n+1)` is even,
and a bridge of length `N` is at a site of `polymerIndices n` at each time `1, …, N`. The general
counting facts are in `RandomWalk.Counting`.

Origin: Run 087 (split from pos_F1 by the intake audit).
-/

public section

namespace GreensCDRP

open RandomWalk

/-- The polymer length `N = 2(n+1)` is even. -/
theorem even_polymerLength (n : ℕ) : Even (polymerLength n) :=
  ⟨n + 1, by unfold polymerLength; ring⟩

/-- A bridge of length `N = 2(n+1)` is at a site of `polymerIndices n` at each time
`1 ≤ i ≤ N`. -/
theorem mem_polymerIndices_of_mem_walkBridges {n : ℕ} {e : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ polymerLength n) :
    (i, walkPosition e i) ∈ polymerIndices n := by
  obtain ⟨hab, hev⟩ := abs_walkPosition_le_and_even he hiN
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter]
  exact ⟨i, ⟨hi1, hiN⟩, walkPosition e i, ⟨abs_le.mp hab, hev⟩, rfl⟩

end GreensCDRP

end
