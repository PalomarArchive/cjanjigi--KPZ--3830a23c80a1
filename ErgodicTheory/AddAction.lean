module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Logic.Function.Iterate

/-! Natural iterates of additive actions, as used in Appendix B, `lm:Bus54`. -/

@[expose] public section

namespace ErgodicTheory

/-- Iterating an additive action follows the natural multiples of its time;
the ray identity used in Appendix B, `lm:Bus54`. -/
theorem iterate_add_action {A Ω : Type*} [AddMonoid A]
    (T : A → Ω → Ω) (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (z : A) (n : ℕ) (ω : Ω) : (T z)^[n] ω = T (n • z) ω := by
  -- The identity starts the ray; each iterate appends one action step.
  induction n generalizing ω with
  | zero => simpa only [Function.iterate_zero_apply, zero_nsmul] using (h0 ω).symm
  | succ n hn =>
    rw [Function.iterate_succ_apply, hn, succ_nsmul, hadd]

end ErgodicTheory
