module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-! Deterministic positivity and window bounds read from `rem:nogo`. -/

@[expose] public section
namespace GreensCDRP.Continuity

/-- At one realization, `rem:nogo` gives positivity everywhere and a nonnegative
upper-bound constant on each positive time and temperature window. -/
theorem polynomial_bounds_readout (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hg : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
        β ∈ Set.Icc (-B) B →
        C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ z (⟨(s, y, t, x), h⟩, β) ∧
          z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    (∀ (s y t x β : ℝ) (h : s ≤ t), 0 < z (⟨(s, y, t, x), h⟩, β)) ∧
    (∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      |s| ≤ T → |t| ≤ T → |β| ≤ B →
        z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) := by
  -- The reciprocal bound gives positivity on a window containing the chosen point.
  constructor
  · intro s y t x β h
    obtain ⟨C, hC, hb⟩ := hg (|s| + |t| + 1) (|β| + 1) (by positivity) (by positivity)
    have hs : s ∈ Set.Icc (-(|s| + |t| + 1)) (|s| + |t| + 1) :=
      abs_le.mp (by linarith [abs_nonneg t])
    have ht : t ∈ Set.Icc (-(|s| + |t| + 1)) (|s| + |t| + 1) :=
      abs_le.mp (by linarith [abs_nonneg s])
    have hβ : β ∈ Set.Icc (-(|β| + 1)) (|β| + 1) := abs_le.mp (by linarith)
    exact lt_of_lt_of_le (mul_pos (inv_pos.2 hC) (inv_pos.2 (by positivity)))
      (hb s y t x β h hs ht hβ).1
  · -- Read the upper bound on the supplied window without changing its parameters.
    intro T B hT hB
    obtain ⟨C, hC, hb⟩ := hg T B hT hB
    exact ⟨C, hC.le, fun s y t x β h hs ht hβ =>
      (hb s y t x β h (abs_le.mp hs) (abs_le.mp ht) (abs_le.mp hβ)).2⟩

/-- The upper bound of `rem:nogo` extends to arbitrary window parameters by choosing
a larger positive window; the constant still depends only on those parameters and the realization. -/
theorem polynomial_upper_bound_all_windows (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hg : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
        β ∈ Set.Icc (-B) B →
        C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ z (⟨(s, y, t, x), h⟩, β) ∧
          z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    ∀ T B : ℝ, ∃ C : ℝ, ∀ (s y t x β : ℝ) (h : s ≤ t),
      |s| ≤ T → |t| ≤ T → |β| ≤ B →
        z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
  intro T B
  -- Enlarge the two windows before reading out their common upper constant.
  obtain ⟨C, -, hb⟩ := (polynomial_bounds_readout z hg).2
    (|T| + 1) (|B| + 1) (by positivity) (by positivity)
  refine ⟨C, fun s y t x β h hs ht hβ => ?_⟩
  exact hb s y t x β h (by linarith [le_abs_self T])
    (by linarith [le_abs_self T]) (by linarith [le_abs_self B])

end GreensCDRP.Continuity
end
