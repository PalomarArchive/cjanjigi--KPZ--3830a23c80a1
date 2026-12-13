module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeInvariantTailField
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

private theorem shift_add {E : Type*} (a b : ℚ) :
    rationalTimeShift (a + b) =
      (rationalTimeShift a : (ℚ → E) → (ℚ → E)) ∘ rationalTimeShift b := by
  funext ω s
  change ω (s + (a + b)) = ω ((s + a) + b)
  rw [add_assoc]

private theorem shift_zero {E : Type*} :
    (rationalTimeShift 0 : (ℚ → E) → (ℚ → E)) = id := by
  funext ω s
  change ω (s + 0) = ω s
  rw [add_zero]

private theorem invariant_int_mul {E : Type*} (A : Set (ℚ → E)) (q : ℚ)
    (h : rationalTimeShift q ⁻¹' A = A) (k : ℤ) :
    rationalTimeShift ((k : ℚ) * q) ⁻¹' A = A := by
  -- Invertibility makes the stabilizing shifts an additive subgroup.
  let H : AddSubgroup ℚ :=
    { carrier := {a | rationalTimeShift a ⁻¹' A = A}
      zero_mem' := by
        change rationalTimeShift 0 ⁻¹' A = A
        rw [shift_zero, preimage_id]
      add_mem' := by
        intro a b ha hb
        change rationalTimeShift (a + b) ⁻¹' A = A
        rw [shift_add, preimage_comp, ha, hb]
      neg_mem' := by
        intro a ha
        change rationalTimeShift (-a) ⁻¹' A = A
        have hinv := congrArg (fun B => rationalTimeShift (-a) ⁻¹' B) ha
        rw [← preimage_comp, ← shift_add] at hinv
        simpa only [add_neg_cancel, shift_zero, preimage_id] using hinv.symm }
  have hq : q ∈ H := h
  have hk : (k : ℚ) * q ∈ H := by
    simpa only [zsmul_eq_mul] using H.zsmul_mem hq k
  exact hk

/-- The cyclic invariant tail fields decrease and exhaust rational shift invariance.
This supplies the rational-skeleton field step in Dynkin's Theorem 12.1. -/
theorem rationalTime_cyclicInvariantFields {E : Type*} [MeasurableSpace E] :
    let F : ℕ → MeasurableSpace (ProcessPath (fun _ : ℚ => E)) := fun n =>
      @MeasurableSpace.invariants _ (rationalTimeTailField E)
        (rationalTimeShift ((Nat.factorial n : ℚ)⁻¹))
    Antitone F ∧ (⨅ n, F n) = rationalTimeInvariantTailField E := by
  dsimp only
  constructor
  · intro m n hmn A hA
    refine ⟨hA.1, ?_⟩
    -- Factorial divisibility embeds each earlier cyclic group into the later one.
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmn
    have hmul : ((k : ℤ) : ℚ) * (Nat.factorial n : ℚ)⁻¹ =
        (Nat.factorial m : ℚ)⁻¹ := by
      have hm : (Nat.factorial m : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      rw [hk, Nat.cast_mul]
      have hk0 : (k : ℚ) ≠ 0 := by
        intro hz
        have hn : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        apply hn
        rw [hk, Nat.cast_mul, hz, mul_zero]
      push_cast
      field_simp
    rw [← hmul]
    exact invariant_int_mul A _ hA.2 k
  · apply le_antisymm
    · intro A hA
      rw [MeasurableSpace.measurableSet_iInf] at hA ⊢
      intro q
      refine ⟨(hA 0).1, ?_⟩
      -- Every rational is an integer multiple of the factorial step at its denominator.
      obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos (le_refl q.den)
      have hmul : (((q.num * (k : ℤ) : ℤ) : ℚ) *
          (Nat.factorial q.den : ℚ)⁻¹) = q := by
        have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        have hk0 : (k : ℚ) ≠ 0 := by
          intro hz
          have hn : (Nat.factorial q.den : ℚ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero q.den
          apply hn
          rw [hk, Nat.cast_mul, hz, mul_zero]
        conv_rhs => rw [← q.num_div_den]
        rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        field_simp
      rw [← hmul]
      exact invariant_int_mul A _ (hA q.den).2 _
    · exact le_iInf fun n => iInf_le _ ((Nat.factorial n : ℚ)⁻¹)

end ExtremeDecomposition

end
