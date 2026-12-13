module

public import PathLaws.Brownian.FeynmanKacRegularity.PathCalculus

/-! # The deterministic suffix-exponential identity in [BI-4.6] -/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Differentiating the exponential of the suffix integral in its starting time
gives the deterministic identity underlying Duhamel's formula in [BI-4.6].
The suffix weight is written as the full weight times the inverse prefix weight.
All finite-time integrals in the formula are integrable. -/
theorem exp_integral_suffix_identity (φ : C(ℝ≥0, ℝ)) (q : ℝ≥0) (g : ℝ) :
    (∀ v : ℝ≥0, Integrable (fun u : Iic v => φ u.1) (occupationTimeMeasure v)) ∧
    Integrable (fun v : Iic q => φ v.1 *
      Real.exp (-(∫ u : Iic v.1, φ u.1 ∂occupationTimeMeasure v.1)) *
      Real.exp ((∫ u : Iic q, φ u.1 ∂occupationTimeMeasure q) + g))
      (occupationTimeMeasure q) ∧
    Real.exp ((∫ u : Iic q, φ u.1 ∂occupationTimeMeasure q) + g) = Real.exp g +
      ∫ v : Iic q, φ v.1 *
        Real.exp (-(∫ u : Iic v.1, φ u.1 ∂occupationTimeMeasure v.1)) *
        Real.exp ((∫ u : Iic q, φ u.1 ∂occupationTimeMeasure q) + g)
        ∂occupationTimeMeasure q := by
  let ψ : ℝ → ℝ := fun r => φ r.toNNReal
  let A : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, ψ t
  have hψ : Continuous ψ := φ.continuous.comp continuous_real_toNNReal
  have hA (r : ℝ) : HasDerivAt A (ψ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 r)
      hψ.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun r => (hA r).continuousAt
  have hreal (v : ℝ≥0) :
      (∫ u : Iic v, φ u.1 ∂occupationTimeMeasure v) = A v :=
    (time_integral_real_formula id continuous_id φ v).2.2
  have hφi (v : ℝ≥0) : Integrable (fun u : Iic v => φ u.1) (occupationTimeMeasure v) :=
    (time_integral_real_formula id continuous_id φ v).1
  -- The fundamental theorem in the starting time integrates the suffix derivative.
  have hd (r : ℝ) : HasDerivAt (fun t => -Real.exp (-A t))
      (ψ r * Real.exp (-A r)) r := by
    convert! ((hA r).neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  have hFTC : (∫ r in (0 : ℝ)..(q : ℝ), ψ r * Real.exp (-A r)) =
      1 - Real.exp (-A q) := by
    calc
      _ = -Real.exp (-A q) - (-Real.exp (-A 0)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r => -Real.exp (-A r)) (a := 0) (b := (q : ℝ))
          (fun r _ => hd r)
          ((hψ.mul (Real.continuous_exp.comp hAc.neg)).intervalIntegrable 0 q)
      _ = _ := by simp only [A, intervalIntegral.integral_same, neg_zero, Real.exp_zero]; ring
  let K : C(ℝ≥0, ℝ) := ⟨fun v => φ v * Real.exp (-A v),
    φ.continuous.mul (Real.continuous_exp.comp (hAc.comp NNReal.continuous_coe).neg)⟩
  have hKi : Integrable (fun v : Iic q => K v.1) (occupationTimeMeasure q) :=
    (time_integral_real_formula id continuous_id K q).1
  have hKint : (∫ v : Iic q, K v.1 ∂occupationTimeMeasure q) =
      1 - Real.exp (-A q) := by
    have he : (∫ v : Iic q, K v.1 ∂occupationTimeMeasure q) =
        ∫ r in (0 : ℝ)..(q : ℝ), K r.toNNReal :=
      (time_integral_real_formula id continuous_id K q).2.2
    rw [he]
    calc
      _ = ∫ r in (0 : ℝ)..(q : ℝ), ψ r * Real.exp (-A r) := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hr0 : 0 ≤ r := (uIcc_of_le q.2 ▸ hr).1
        change φ r.toNNReal * Real.exp (-A (r.toNNReal : ℝ)) =
          φ r.toNNReal * Real.exp (-A r)
        rw [Real.coe_toNNReal r hr0]
      _ = _ := hFTC
  let W := Real.exp (A q + g)
  have hpoint (v : Iic q) : K v.1 * W = φ v.1 *
      Real.exp (-(∫ u : Iic v.1, φ u.1 ∂occupationTimeMeasure v.1)) *
      Real.exp ((∫ u : Iic q, φ u.1 ∂occupationTimeMeasure q) + g) := by
    rw [hreal v.1, hreal q]
    rfl
  refine ⟨hφi, (hKi.mul_const W).congr (Filter.Eventually.of_forall hpoint), ?_⟩
  have hcancel : Real.exp (-A q) * W = Real.exp g := by
    dsimp only [W]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp g + (1 - Real.exp (-A q)) * W := by
      rw [hreal q]
      change W = Real.exp g + (1 - Real.exp (-A q)) * W
      rw [sub_mul, one_mul, hcancel]
      ring
    _ = Real.exp g + ∫ v : Iic q, K v.1 * W ∂occupationTimeMeasure q := by
      rw [integral_mul_const, hKint]
    _ = _ := congrArg (Real.exp g + ·)
      (integral_congr_ae (Filter.Eventually.of_forall hpoint))

end PathLaws.FeynmanKacRegularityAux
