module

public import Mathlib.Order.Directed
public import Mathlib.Order.Monotone.Basic
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence

@[expose] public section

namespace ExtremeDecomposition

/-- A cofinal sequence in a directed preorder admits a monotone cofinal replacement,
as needed in Dynkin Theorem 5.1 with corrections DY-E09 and DY-E34. -/
theorem exists_monotone_cofinalSequence_provider {L : Type*} [Preorder L]
    (hdirected : IsDirected L (· ≤ ·)) (Λn : ℕ → L)
    (hcofinal : IsCofinalSequence Λn) :
    ∃ Γn : ℕ → L, Monotone Γn ∧ IsCofinalSequence Γn := by
  classical
  -- Choose a common upper bound for each pair of indices.
  have hbound (a b : L) : ∃ c : L, a ≤ c ∧ b ≤ c :=
    hdirected.directed a b
  let upper : L → L → L := fun a b => Classical.choose (hbound a b)
  have hupper (a b : L) : a ≤ upper a b ∧ b ≤ upper a b :=
    Classical.choose_spec (hbound a b)
  -- Recursively dominate the previous choice and the next supplied term.
  let Γn : ℕ → L := fun n => Nat.rec (Λn 0) (fun k prev => upper prev (Λn (k + 1))) n
  have hstep (n : ℕ) : Γn n ≤ Γn (n + 1) :=
    (hupper (Γn n) (Λn (n + 1))).1
  have hmonotone : Monotone Γn := monotone_nat_of_le_succ hstep
  have hdominate (n : ℕ) : Λn n ≤ Γn n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hupper (Γn n) (Λn (n + 1))).2
  -- Domination transfers cofinality to the monotone sequence.
  have hcofinalΓ : IsCofinalSequence Γn := by
    intro Λ
    obtain ⟨n, hn⟩ := hcofinal Λ
    exact ⟨n, hn.trans (hdominate n)⟩
  exact ⟨Γn, hmonotone, hcofinalΓ⟩

end ExtremeDecomposition

end
