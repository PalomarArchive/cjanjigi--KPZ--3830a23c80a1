module

public import GaussianAnalysis.Probability.GaussianAbsoluteMoments

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The finite-sum power estimate used for the quartic weight in `eq:Q2pt`. -/
theorem quartic_weight_pow_eight_le (x y a b : ℝ) :
    (1 + |x| ^ 4 + |y| ^ 4 + |a| ^ 4 + |b| ^ 4) ^ 8 ≤
      5 ^ 7 * (1 + |x| ^ 32 + |y| ^ 32 + |a| ^ 32 + |b| ^ 32) := by
  -- Apply the power mean inequality to the five nonnegative summands.
  have h := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin 5))
    (fun _ => (1 / 5 : ℝ)) ![1, |x| ^ 4, |y| ^ 4, |a| ^ 4, |b| ^ 4]
    (by intro i hi; norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by intro i hi; fin_cases i <;> simp) 8
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero] at h
  have hleft : (1 / 5 : ℝ) * 1 + ((1 / 5 : ℝ) * |x| ^ 4 +
      ((1 / 5 : ℝ) * |y| ^ 4 + ((1 / 5 : ℝ) * |a| ^ 4 + (1 / 5 : ℝ) * |b| ^ 4))) =
      (1 / 5 : ℝ) * (1 + |x| ^ 4 + |y| ^ 4 + |a| ^ 4 + |b| ^ 4) := by ring
  rw [hleft, mul_pow] at h
  norm_num only [one_pow, ← pow_mul, Nat.reduceMul] at h
  norm_num only [one_div, inv_pow, show (5 : ℝ) ^ 8 = 390625 by norm_num,
    show (5 : ℝ) ^ 7 = 78125 by norm_num] at *
  linarith only [h]

/-- The order-32 Gaussian estimate used in `eq:Q2pt`, in natural-power notation. -/
theorem gaussian_abs_pow_thirty_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (v : ℝ≥0),
      Integrable (fun w : ℝ => |w| ^ (32 : ℕ)) (gaussianReal m v) ∧
      (∫ w : ℝ, |w| ^ (32 : ℕ) ∂gaussianReal m v) ≤
        C * ((v : ℝ) ^ (16 : ℕ) + |m| ^ (32 : ℕ)) := by
  -- Specialize the accepted absolute-moment theorem, including zero variance.
  obtain ⟨C, hC, h⟩ :=
    GaussianAnalysis.gaussianReal_abs_rpow_moment_le 32 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro m v
  obtain ⟨hi, hb⟩ := h m v
  have heq : (fun w : ℝ => |w| ^ (32 : ℝ)) = (fun w : ℝ => |w| ^ (32 : ℕ)) := by
    funext w
    exact Real.rpow_natCast _ _
  rw [heq] at hi
  rw [heq] at hb
  refine ⟨hi, ?_⟩
  rw [show (32 : ℝ) / 2 = 16 by norm_num] at hb
  rw [show (v : ℝ) ^ (16 : ℝ) = (v : ℝ) ^ (16 : ℕ) from Real.rpow_natCast _ _,
    show |m| ^ (32 : ℝ) = |m| ^ (32 : ℕ) from Real.rpow_natCast _ _] at hb
  exact hb


/-- The integration step for the quartic weight in `eq:Q2pt` reduces it to two
coordinate moments of order 32. -/
theorem quartic_weight_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y : ℝ) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun w => |f w| ^ (32 : ℕ)) μ)
    (hgi : Integrable (fun w => |g w| ^ (32 : ℕ)) μ) :
    Integrable (fun w => (1 + |x| ^ 4 + |y| ^ 4 + |f w| ^ 4 + |g w| ^ 4) ^ 8) μ ∧
      (∫ w, (1 + |x| ^ 4 + |y| ^ 4 + |f w| ^ 4 + |g w| ^ 4) ^ 8 ∂μ) ≤
        5 ^ 7 * (1 + |x| ^ 32 + |y| ^ 32 +
          (∫ w, |f w| ^ (32 : ℕ) ∂μ) + (∫ w, |g w| ^ (32 : ℕ) ∂μ)) := by
  -- Integrate the finite-sum bound, retaining integrability of the weight.
  have hdom : Integrable (fun w => (5 : ℝ) ^ 7 *
      (1 + |x| ^ 32 + |y| ^ 32 + |f w| ^ (32 : ℕ) + |g w| ^ (32 : ℕ))) μ :=
    (((integrable_const (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ))).add hfi).add hgi).const_mul _
  have hi : Integrable
      (fun w => (1 + |x| ^ 4 + |y| ^ 4 + |f w| ^ 4 + |g w| ^ 4) ^ 8) μ := by
    apply hdom.mono' (by fun_prop)
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact quartic_weight_pow_eight_le x y (f w) (g w)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, (5 : ℝ) ^ 7 *
        (1 + |x| ^ 32 + |y| ^ 32 + |f w| ^ (32 : ℕ) + |g w| ^ (32 : ℕ)) ∂μ :=
      integral_mono hi hdom (fun w => quartic_weight_pow_eight_le x y (f w) (g w))
    _ = _ := by
      rw [integral_const_mul]
      rw [integral_add (f := fun w => 1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ) + |f w| ^ (32 : ℕ))
        (g := fun w => |g w| ^ (32 : ℕ))
        ((integrable_const _).add hfi) hgi]
      rw [integral_add (f := fun _ : Ω => 1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ))
        (g := fun w => |f w| ^ (32 : ℕ)) (integrable_const _) hfi, integral_const]
      simp only [probReal_univ, one_smul]

end GreensCDRP
