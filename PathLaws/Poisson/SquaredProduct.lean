module

public import PathLaws.Frozen.KH.PoissonSimplex.Q
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

namespace PathLaws.Poisson

/-- H `poi`: the zero count at zero duration has mass one. -/
theorem q_zero_zero_impl : q 0 0 = 1 := by
  have h : poisson_domain 0 0 := ⟨le_rfl, le_rfl⟩
  rw [q, dite_eq_left h]
  change (ProbabilityTheory.poissonMeasure (0 : NNReal)).real {(0 : ℕ)} = 1
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num

/-- H `poi`: on its support the Poisson mass has its exponential formula. -/
theorem q_formula (n : ℤ) (y : ℝ) (hn : 0 ≤ n) (hy : 0 ≤ y) :
    q n y = Real.exp (-y) * y ^ n.toNat / (n.toNat.factorial : ℝ) := by
  have h : poisson_domain n y := ⟨hn, hy⟩
  rw [q, dite_eq_left h]
  change (ProbabilityTheory.poissonMeasure (⟨y, hy⟩ : NNReal)).real {n.toNat} = _
  exact ProbabilityTheory.poissonMeasure_real_singleton _ _

/-- H `lem:q2prod`, KH-E38: Stirling bounds, with the zero count included. -/
theorem inv_factorial_sq_le_impl :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ,
      1 / (j.factorial : ℝ) ^ 2 ≤
        C₀ * (2 : ℝ) ^ (2 * j) /
          ((2 * j).factorial * Real.sqrt (Real.pi * (max j 1 : ℕ))) := by
  let B := Stirling.stirlingSeq 1
  have hB : 0 < B := Stirling.stirlingSeq'_pos 0
  let C := max (B / Real.sqrt Real.pi) (Real.sqrt Real.pi)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hC : 0 < C := lt_of_lt_of_le hpi (le_max_right _ _)
  refine ⟨C, hC, fun j => ?_⟩
  -- Enlarge the constant to cover the zero-count mass.
  by_cases hj : j = 0
  · subst j
    have hz : (1 : ℝ) ≤ C / Real.sqrt Real.pi :=
      (le_div_iff₀ hpi).mpr (by simpa only [one_mul] using
        (le_max_right (B / Real.sqrt Real.pi) (Real.sqrt Real.pi)))
    simpa only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow, one_div_one,
      Nat.mul_zero, max_eq_right (by omega : 0 ≤ 1), mul_one, one_mul] using hz
  have hjp : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  -- The monotone Stirling sequence bounds the doubled factorial from above.
  have hu : ((2 * j).factorial : ℝ) ≤
      B * (Real.sqrt (2 * (2 * j : ℕ)) * (((2 * j : ℕ) : ℝ) / Real.exp 1) ^ (2 * j)) := by
    have ht := Stirling.stirlingSeq'_antitone (show 0 ≤ 2 * j - 1 from Nat.zero_le _)
    have htwo : 2 * j - 1 + 1 = 2 * j := by omega
    simp only [Function.comp_def, Nat.succ_eq_add_one, zero_add, htwo] at ht
    dsimp only [Stirling.stirlingSeq] at ht
    exact (div_le_iff₀ (by positivity)).mp ht
  -- The lower Stirling bound controls the square of the original factorial.
  have hl := Stirling.le_factorial_stirling j
  let t : ℝ := ((j : ℝ) / Real.exp 1) ^ j
  have ht : 0 ≤ t := by positivity
  have hscale : (((2 * j : ℕ) : ℝ) / Real.exp 1) ^ (2 * j) =
      (2 : ℝ) ^ (2 * j) * t ^ 2 := by
    calc
      _ = (2 * ((j : ℝ) / Real.exp 1)) ^ (2 * j) := by push_cast; congr 1; ring
      _ = _ := by
        rw [mul_pow, Nat.mul_comm 2 j]
        simp only [pow_mul, t]
  have hs₁ : Real.sqrt (2 * (2 * j : ℕ)) * Real.sqrt (Real.pi * (j : ℝ)) =
      2 * (j : ℝ) * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have he : (2 * (2 * j : ℕ) : ℝ) * (Real.pi * (j : ℝ)) =
        (2 * (j : ℝ)) ^ 2 * Real.pi := by push_cast; ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hl₂ : Real.pi * (2 * (j : ℝ)) * t ^ 2 ≤ (j.factorial : ℝ) ^ 2 := by
    change Real.sqrt (2 * Real.pi * (j : ℝ)) * t ≤ (j.factorial : ℝ) at hl
    have h := mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt (2 * Real.pi * j) * t) hl
    rw [← sq, mul_pow, Real.sq_sqrt (by positivity)] at h
    convert h using 1 <;> ring
  -- Cancel the common exponential powers and square-root factors.
  have hden : ((2 * j).factorial : ℝ) * Real.sqrt (Real.pi * (j : ℝ)) ≤
      C * (2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2 := by
    calc
      _ ≤ (B * (Real.sqrt (2 * (2 * j : ℕ)) *
          (((2 * j : ℕ) : ℝ) / Real.exp 1) ^ (2 * j))) *
          Real.sqrt (Real.pi * (j : ℝ)) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (B / Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * j) *
          (Real.pi * (2 * (j : ℝ)) * t ^ 2) := by
        rw [hscale]
        calc
          _ = B * (Real.sqrt (2 * (2 * j : ℕ)) * Real.sqrt (Real.pi * (j : ℝ))) *
              (2 : ℝ) ^ (2 * j) * t ^ 2 := by ring
          _ = _ := by
            rw [hs₁]
            have he : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
              exact (div_eq_iff hpi.ne').mpr (by rw [← sq, Real.sq_sqrt Real.pi_pos.le])
            calc
              _ = B * (2 : ℝ) ^ (2 * j) * (2 * (j : ℝ)) * t ^ 2 * Real.sqrt Real.pi := by ring
              _ = B * (2 : ℝ) ^ (2 * j) * (2 * (j : ℝ)) * t ^ 2 *
                  (Real.pi / Real.sqrt Real.pi) := by rw [he]
              _ = _ := by ring
      _ ≤ C * (2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2 := by
        gcongr
        exact le_max_left _ _
  rw [max_eq_left hj1]
  apply (div_le_div_iff₀ (by positivity : 0 < (j.factorial : ℝ) ^ 2)
    (by positivity : 0 < ((2 * j).factorial : ℝ) * Real.sqrt (Real.pi * (j : ℝ)))).mpr
  simpa only [one_mul] using hden

end PathLaws.Poisson

end
