module

public import KPZHorizon.Frozen.OCY.BoundaryLimit.BoundaryMeanGrowth
public import GreensCDRP.Frozen.SHE.SheInitialData
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `lem:L1conv_bd`, KH-E51: the mean growth hypothesis gives Gaussian
integrability of almost every boundary profile at every positive weight. -/
theorem ae_she_initial_data_of_boundary_mean_growth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) (hpos : ∀ ω x, 0 < f ω x)
    (hgrowth : boundary_mean_growth P f) :
    ∀ᵐ ω ∂P, GreensCDRP.she_initial_data (f ω) := by
  obtain ⟨α, hα, hmean⟩ := hgrowth
  have hsection (ω : Ω) : Measurable (f ω) :=
    hf.comp measurable_prodMk_left
  -- Complete the square to dominate the weighted mean by an integrable Gaussian.
  have hweight (a : ℝ) (ha : 0 < a) :
      ∀ᵐ ω ∂P, Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * f ω x) := by
    let F : Ω × ℝ → ℝ := fun p => Real.exp (-(a * p.2 ^ 2)) * f p.1 p.2
    have hF : Measurable F := by
      exact (by fun_prop : Measurable (fun p : Ω × ℝ => Real.exp (-(a * p.2 ^ 2)))).mul hf
    have hnonneg (ω : Ω) (x : ℝ) : 0 ≤ F (ω, x) :=
      mul_nonneg (Real.exp_pos _).le (hpos ω x).le
    have henvelope : Integrable (fun x : ℝ =>
        Real.exp (α ^ 2 / (2 * a)) * Real.exp (-((a / 2) * x ^ 2))) :=
      by simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul
          (Real.exp (α ^ 2 / (2 * a)))
    have hbound (x : ℝ) :
        (∫ ω, ‖F (ω, x)‖ ∂P) ≤
          Real.exp (α ^ 2 / (2 * a)) * Real.exp (-((a / 2) * x ^ 2)) := by
      have hquad : α * |x| ≤ (a / 2) * x ^ 2 + α ^ 2 / (2 * a) := by
        have hs := sq_nonneg (a * |x| - α)
        have habs : |x| ^ 2 = x ^ 2 := sq_abs x
        have hden : 0 < 2 * a := by positivity
        apply (mul_le_mul_iff_right₀ hden).mp
        field_simp

        nlinarith [hs]
      simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _ _)]
      change (∫ ω, Real.exp (-(a * x ^ 2)) * f ω x ∂P) ≤ _
      rw [integral_const_mul]
      calc
        _ ≤ Real.exp (-(a * x ^ 2)) * Real.exp (α * |x|) :=
          mul_le_mul_of_nonneg_left (hmean x).2 (Real.exp_pos _).le
        _ = Real.exp (-(a * x ^ 2) + α * |x|) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (α ^ 2 / (2 * a) - (a / 2) * x ^ 2) :=
          Real.exp_le_exp.mpr (by linarith only [hquad])
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]
    -- The product integrability criterion is Tonelli for the ENNReal norm integral.
    have hprod : Integrable F (P.prod volume) := by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).2
      refine ⟨ae_of_all _ (fun x => (hmean x).1.const_mul (Real.exp (-(a * x ^ 2)))), ?_⟩
      exact henvelope.mono' hF.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => norm_nonneg _))]
          exact hbound x))
    exact hprod.prod_right_ae
  -- A countable family provides a single event for every positive real weight.
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      Integrable (fun x : ℝ => Real.exp (-((1 / ((n : ℝ) + 1)) * x ^ 2)) * f ω x) :=
    ae_all_iff.mpr (fun n => hweight _ (by positivity))
  filter_upwards [hall] with ω hω
  refine ⟨(hsection ω).aemeasurable, hpos ω, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  apply (hω n).mono' ((by fun_prop : Measurable (fun x : ℝ =>
    Real.exp (-(a * x ^ 2)) * f ω x))).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (hpos ω x))]
  apply mul_le_mul_of_nonneg_right _ (hpos ω x).le
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg x]

end KPZHorizon

end
