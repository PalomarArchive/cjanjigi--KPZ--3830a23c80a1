module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Elementary quadratic Laplace bounds, uniform in bounded linear tilts; used in `int-shape` and `cor:StHom`. -/

@[expose] public section

namespace GaussianAnalysis
open MeasureTheory Set

/-- Completing the square identifies the maximum of a concave quadratic; used in `int-shape` and `cor:StHom`. -/
theorem quadratic_complete_square {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    b * x - a * x ^ 2 = b ^ 2 / (4 * a) - a * (x - b / (2 * a)) ^ 2 := by
  field_simp [ha.ne']
  ring

/-- A concave quadratic is bounded above by its value at its maximizer; used in `int-shape` and `cor:StHom`. -/
theorem quadratic_le_max {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    b * x - a * x ^ 2 ≤ b ^ 2 / (4 * a) := by
  rw [quadratic_complete_square ha]
  exact sub_le_self _ (mul_nonneg ha.le (sq_nonneg _))

/-- On a radius-r neighborhood of the maximizer the quadratic loses at most a r²; used in `int-shape` and `cor:StHom`. -/
theorem quadratic_max_sub_le {a b x r : ℝ} (ha : 0 < a)
    (hx : |x - b / (2 * a)| ≤ r) :
    b ^ 2 / (4 * a) - a * r ^ 2 ≤ b * x - a * x ^ 2 := by
  rw [quadratic_complete_square ha]
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hs : (x - b / (2 * a)) ^ 2 ≤ r ^ 2 := by
    exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) hr).2 hx)
  nlinarith

/-- The integral over a finite-measure set is bounded by its measure times the
exponential of the quadratic maximum. The bound is uniform over the set; used in `int-shape` and `cor:StHom`. -/
theorem integral_exp_quadratic_le {a : ℝ} (ha : 0 < a) (b t : ℝ) (ht : 0 ≤ t)
    {s : Set ℝ} (hs : MeasurableSet s) (hfinite : volume s ≠ ⊤)
    (hf : IntegrableOn (fun x => Real.exp (t * (b * x - a * x ^ 2))) s) :
    (∫ x in s, Real.exp (t * (b * x - a * x ^ 2))) ≤
      volume.real s * Real.exp (t * (b ^ 2 / (4 * a))) := by
  have hpoint (x : ℝ) : Real.exp (t * (b * x - a * x ^ 2)) ≤
      Real.exp (t * (b ^ 2 / (4 * a))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (quadratic_le_max ha b x) ht)
  simpa only [setIntegral_const, smul_eq_mul] using
    (setIntegral_mono_on hf (integrableOn_const hfinite) hs (fun x _ => hpoint x))

/-- The clamped unconstrained maximizer gives the exact maximum on a closed
interval, including endpoint optima; used in `int-shape` and `cor:StHom`. -/
theorem quadratic_le_clamped_max {a b l u x : ℝ} (ha : 0 < a)
    (hlu : l ≤ u) (hx : x ∈ Icc l u) :
    b * x - a * x ^ 2 ≤
      b * min (max (b / (2 * a)) l) u - a * (min (max (b / (2 * a)) l) u) ^ 2 := by
  -- Projection onto the interval decreases the distance to the unconstrained optimum.
  have hdist : (min (max (b / (2 * a)) l) u - b / (2 * a)) ^ 2 ≤
      (x - b / (2 * a)) ^ 2 := by
    by_cases hl : b / (2 * a) ≤ l
    · rw [max_eq_right hl, min_eq_left hlu]
      have hp := mul_nonneg (sub_nonneg.mpr hx.1)
        (show 0 ≤ x + l - 2 * (b / (2 * a)) by linarith [hx.1])
      nlinarith
    · rw [max_eq_left (le_of_not_ge hl)]
      by_cases hu : b / (2 * a) ≤ u
      · rw [min_eq_left hu, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [min_eq_right (le_of_not_ge hu)]
        have hp := mul_nonneg (sub_nonneg.mpr hx.2)
          (show 0 ≤ 2 * (b / (2 * a)) - u - x by linarith [hx.2])
        nlinarith
  rw [quadratic_complete_square ha, quadratic_complete_square ha]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hdist ha.le) _

/-- The interval Laplace upper bound uses the exact restricted maximum,
including when it is at an endpoint; used in `int-shape` and `cor:StHom`. -/
theorem integral_exp_quadratic_Icc_le {a : ℝ} (ha : 0 < a) (b t l u : ℝ)
    (ht : 0 ≤ t) (hlu : l ≤ u)
    (hf : IntegrableOn (fun x => Real.exp (t * (b * x - a * x ^ 2))) (Icc l u)) :
    (∫ x in Icc l u, Real.exp (t * (b * x - a * x ^ 2))) ≤
      (u - l) * Real.exp (t *
        (b * min (max (b / (2 * a)) l) u -
          a * (min (max (b / (2 * a)) l) u) ^ 2)) := by
  -- Integrate the sharp pointwise bound over the interval.
  have hpoint (x : ℝ) (hx : x ∈ Icc l u) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (quadratic_le_clamped_max (b := b) ha hlu hx) ht)
  have hbound := setIntegral_mono_on hf
    (integrableOn_const (ne_of_lt (isCompact_Icc.measure_lt_top (μ := volume))))
    measurableSet_Icc hpoint
  simpa only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlu] using hbound

/-- Integrating on a finite-measure neighborhood of the maximizer gives the
usual Laplace lower bound, with a quadratic loss in the neighborhood radius; used in `int-shape` and `cor:StHom`. -/
theorem integral_exp_quadratic_ge {a : ℝ} (ha : 0 < a) (b t r : ℝ) (ht : 0 ≤ t)
    {s : Set ℝ} (hs : MeasurableSet s) (hfinite : volume s ≠ ⊤)
    (hnear : ∀ x ∈ s, |x - b / (2 * a)| ≤ r)
    (hf : IntegrableOn (fun x => Real.exp (t * (b * x - a * x ^ 2))) s) :
    volume.real s * Real.exp (t * (b ^ 2 / (4 * a) - a * r ^ 2)) ≤
      ∫ x in s, Real.exp (t * (b * x - a * x ^ 2)) := by
  apply setIntegral_ge_of_const_le hs hfinite _ hf
  intro x hx
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (quadratic_max_sub_le ha (hnear x hx)) ht)

/-- Every positive-radius interval about the optimum has an integrable
quadratic exponential and a lower bound with its positive length as prefactor; used in `int-shape` and `cor:StHom`. -/
theorem integral_exp_quadratic_Icc_ge {a : ℝ} (ha : 0 < a) (b t r : ℝ)
    (ht : 0 ≤ t) (hr : 0 < r) :
    IntegrableOn (fun x => Real.exp (t * (b * x - a * x ^ 2)))
      (Icc (b / (2 * a) - r) (b / (2 * a) + r)) ∧
    2 * r * Real.exp (t * (b ^ 2 / (4 * a) - a * r ^ 2)) ≤
      ∫ x in Icc (b / (2 * a) - r) (b / (2 * a) + r),
        Real.exp (t * (b * x - a * x ^ 2)) := by
  have hc : Continuous (fun x : ℝ => Real.exp (t * (b * x - a * x ^ 2))) := by
    fun_prop
  have hi := hc.integrableOn_Icc (μ := volume) (a := b / (2 * a) - r) (b := b / (2 * a) + r)
  refine ⟨hi, ?_⟩
  have hnear : ∀ x ∈ Icc (b / (2 * a) - r) (b / (2 * a) + r),
      |x - b / (2 * a)| ≤ r := by
    intro x hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound := integral_exp_quadratic_ge ha b t r ht measurableSet_Icc
    (ne_of_lt isCompact_Icc.measure_lt_top) hnear hi
  rw [Real.volume_real_Icc_of_le (by linarith)] at hbound
  convert hbound using 1
  ring

/-- Outside a fixed radius a bounded tilt and a small absolute linear error
are absorbed into half of the negative quadratic term, on both half-lines; used in `int-shape` and `cor:StHom`. -/
theorem quadratic_linear_error_le {a b ε M x : ℝ} (ha : 0 < a)
    (hb : |b| ≤ M) (hx : 2 * (M + ε) / a ≤ |x|) :
    b * x + ε * |x| - a * x ^ 2 ≤ -(a / 2) * x ^ 2 := by
  have hbx : b * x ≤ M * |x| :=
    (le_abs_self (b * x)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg x))
  have hrad : 2 * (M + ε) ≤ |x| * a := (div_le_iff₀ ha).mp hx
  have hmul := mul_nonneg (show 0 ≤ a * |x| - 2 * (M + ε) by linarith) (abs_nonneg x)
  nlinarith [sq_abs x]

/-- The Gaussian tail bound is uniform in every tilt with absolute value at
most M, including an absolute linear error. Its radius condition is explicit; used in `int-shape` and `cor:StHom`. -/
theorem integral_exp_quadratic_tail_le {a b ε M R : ℝ} (ha : 0 < a)
    (hb : |b| ≤ M) (hR : 0 ≤ R) (hrad : 2 * (M + ε) / a ≤ R)
    {s : Set ℝ} (hs : MeasurableSet s) (hfar : ∀ x ∈ s, R ≤ |x|)
    (hf : IntegrableOn (fun x => Real.exp (b * x + ε * |x| - a * x ^ 2)) s) :
    (∫ x in s, Real.exp (b * x + ε * |x| - a * x ^ 2)) ≤
      Real.exp (-(a / 4) * R ^ 2) * Real.sqrt (Real.pi / (a / 4)) := by
  -- Absorb the linear terms and split the remaining Gaussian into two factors.
  have hpoint (x : ℝ) (hx : x ∈ s) :
      Real.exp (b * x + ε * |x| - a * x ^ 2) ≤
        Real.exp (-(a / 4) * R ^ 2) * Real.exp (-(a / 4) * x ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have habs := hfar x hx
    have hsq : R ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
    have hbase := quadratic_linear_error_le ha hb (hrad.trans habs)
    nlinarith
  have hg := (integrable_exp_neg_mul_sq (show 0 < a / 4 by positivity)).const_mul
    (Real.exp (-(a / 4) * R ^ 2))
  -- Compare with the whole-line Gaussian integral.
  calc
    _ ≤ ∫ x in s, Real.exp (-(a / 4) * R ^ 2) * Real.exp (-(a / 4) * x ^ 2) :=
      setIntegral_mono_on hf hg.integrableOn hs hpoint
    _ ≤ ∫ x : ℝ, Real.exp (-(a / 4) * R ^ 2) * Real.exp (-(a / 4) * x ^ 2) :=
      integral_mono_measure Measure.restrict_le_self (by filter_upwards with x; positivity) hg
    _ = _ := by rw [integral_const_mul, integral_gaussian]

end GaussianAnalysis
