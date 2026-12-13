module

public import GreensCDRP.Frozen.Assumptions.RhoK

/-!
# Run 057 item KN-D: normalized kernels vanish on the diagonal

At a diagonal point (`t = s`) every positive-order normalized kernel `ρ_k / ρ` is the zero
function: the numerator and the denominator `heat 0 _` both vanish, and Lean divides by `0` to `0`.

Origin: Run 053 (R1, kernel norms); intake audit K (Run 057).
-/

public section

namespace GreensCDRP

/-- At a diagonal point the literal positive-order normalized kernels vanish. -/
theorem normalized_rhoK_at_diagonal (k : ℕ) (s y x : ℝ) :
    (fun q : Fin (k + 1) → ℝ × ℝ => rhoK (k + 1) s y s x q / heat (s - s) (x - y)) =
      0 := by
  funext q
  have hz : heat (s - s) (x - y) = 0 := by
    simp [heat, Set.indicator_of_notMem]
  change rhoK (k + 1) s y s x q / heat (s - s) (x - y) = 0
  rw [hz, div_zero]

end GreensCDRP

end
