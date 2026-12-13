module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic
public import GaussianAnalysis.HeatKernel.ExponentialHalfLine

/-! # Projected exponential tilts of Gaussian densities

The supporting-line estimate for an interval reduces a restricted exponential
moment to a full Gaussian exponential moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GaussianAnalysis

/-- Completing the square turns an exponential tilt of a Gaussian density into
another Gaussian density with the same variance. This is the pointwise identity
underlying `integral_gaussianPDFReal_sub_mul_exp` in `HeatKernel.ExponentialHalfLine`. -/
theorem gaussianPDFReal_mul_exp {d : ℝ≥0} (hd : d ≠ 0) (y a z : ℝ) :
    gaussianPDFReal y d z * Real.exp (a * z) =
      Real.exp (d * a ^ 2 / 2 + a * y) * gaussianPDFReal (y + d * a) d z := by
  have hd' : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hd
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Every real exponential tilt of a positive-variance Gaussian density is
integrable. This adapts the integrability conjunct of
`integral_gaussianPDFReal_sub_mul_exp` in `HeatKernel.ExponentialHalfLine`. -/
theorem integrable_gaussianPDFReal_mul_exp {d : ℝ≥0} (hd : d ≠ 0) (y a : ℝ) :
    Integrable (fun z => gaussianPDFReal y d z * Real.exp (a * z)) := by
  have hk (z : ℝ) : gaussianPDFReal 0 d (y - z) = gaussianPDFReal y d z := by
    simp only [gaussianPDFReal, sub_zero]
    congr 2
    ring
  simpa only [hk] using (integral_gaussianPDFReal_sub_mul_exp d hd a y).1

/-- The full exponential moment of a positive-variance Gaussian density, adapting
the moment conjunct of `integral_gaussianPDFReal_sub_mul_exp` in
`HeatKernel.ExponentialHalfLine`. -/
theorem integral_gaussianPDFReal_mul_exp {d : ℝ≥0} (hd : d ≠ 0) (y a : ℝ) :
    Integrable (fun z => gaussianPDFReal y d z * Real.exp (a * z)) ∧
    (∫ z, gaussianPDFReal y d z * Real.exp (a * z)) =
      Real.exp (d * a ^ 2 / 2 + a * y) := by
  refine ⟨integrable_gaussianPDFReal_mul_exp hd y a, ?_⟩
  have hk (z : ℝ) : gaussianPDFReal 0 d (y - z) = gaussianPDFReal y d z := by
    simp only [gaussianPDFReal, sub_zero]
    congr 2
    ring
  simpa only [hk, add_comm] using (integral_gaussianPDFReal_sub_mul_exp d hd a y).2

private theorem integral_tilt_le {d : ℝ≥0} (hd : d ≠ 0)
    (y a p : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ z ∈ s, (a - p) * (z - d * p) ≤ 0) :
    IntegrableOn (fun z => gaussianPDFReal y d z * Real.exp (a * z)) s ∧
    (∫ z in s, gaussianPDFReal y d z * Real.exp (a * z)) ≤
      Real.exp (d * (a * p - p ^ 2 / 2) + p * y) := by
  refine ⟨(integrable_gaussianPDFReal_mul_exp hd y a).integrableOn, ?_⟩
  have hi := integrable_gaussianPDFReal_mul_exp hd y p
  -- Bound the source tilt by its supporting line on the source set.

  have hpoint (z : ℝ) (hz : z ∈ s) :
      gaussianPDFReal y d z * Real.exp (a * z) ≤
        Real.exp (d * p * (a - p)) *
          (gaussianPDFReal y d z * Real.exp (p * z)) := by
    rw [mul_left_comm, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    nlinarith [h z hz]
  calc
    _ ≤ ∫ z in s, Real.exp (d * p * (a - p)) *
        (gaussianPDFReal y d z * Real.exp (p * z)) :=
      setIntegral_mono_on (integrable_gaussianPDFReal_mul_exp hd y a).integrableOn
        (hi.const_mul _).integrableOn hs hpoint
    _ ≤ ∫ z, Real.exp (d * p * (a - p)) *
        (gaussianPDFReal y d z * Real.exp (p * z)) :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun z => by positivity [gaussianPDFReal_nonneg y d z]))
        (hi.const_mul _)
    _ = _ := by
      rw [integral_const_mul, (integral_gaussianPDFReal_mul_exp hd y p).2, ← Real.exp_add]
      congr 1
      ring

/-- For a source set contained in a closed interval, projecting the tilt to the
interval divided by the duration bounds the restricted heat integral. This is
also valid for open or half-open source intervals by containment. This is the
projected bound in repair KM-E13 for `Zf-bnd1.2`, serving `l2p-bnds`. -/
theorem integral_gaussianPDFReal_mul_exp_le_of_subset_Icc
    {d : ℝ≥0} (hd : d ≠ 0) (y a l u : ℝ) (hlu : l ≤ u)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc l u) :
    let p := max (l / d) (min (u / d) a)
    IntegrableOn (fun z => gaussianPDFReal y d z * Real.exp (a * z)) s ∧
    (∫ z in s, gaussianPDFReal y d z * Real.exp (a * z)) ≤
      Real.exp (d * (a * p - p ^ 2 / 2) + p * y) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd)
  apply integral_tilt_le hd y a _ hs
  intro z hz
  obtain ⟨hzl, hzu⟩ := hsub hz
  have hlu' : l / (d : ℝ) ≤ u / d := div_le_div_of_nonneg_right hlu hd'.le
  rcases le_total a (l / (d : ℝ)) with ha | ha
  · rw [min_eq_right (ha.trans hlu'), max_eq_left ha]
    have hz' : 0 ≤ z - (d : ℝ) * (l / d) := by
      rw [mul_div_cancel₀ _ (ne_of_gt hd')]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hz'
  · rcases le_total a (u / (d : ℝ)) with hb | hb
    · rw [min_eq_right hb, max_eq_right ha, sub_self, zero_mul]
    · rw [min_eq_left hb, max_eq_right hlu']
      have hz' : z - (d : ℝ) * (u / d) ≤ 0 := by
        rw [mul_div_cancel₀ _ (ne_of_gt hd')]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) hz'

/-- A source set to the right of a boundary has the projected-tilt heat bound,
with projection onto the corresponding right half-line of velocities. This is
the right exterior bound in repair KM-E13 for `Zf-bnd1.2`, serving `l2p-bnds`. -/
theorem integral_gaussianPDFReal_mul_exp_le_of_subset_Ici
    {d : ℝ≥0} (hd : d ≠ 0) (y a l : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ici l) :
    let p := max (l / d) a
    IntegrableOn (fun z => gaussianPDFReal y d z * Real.exp (a * z)) s ∧
    (∫ z in s, gaussianPDFReal y d z * Real.exp (a * z)) ≤
      Real.exp (d * (a * p - p ^ 2 / 2) + p * y) := by
  have hd' : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hd
  apply integral_tilt_le hd y a _ hs
  intro z hz
  rcases le_total a (l / (d : ℝ)) with ha | ha
  · rw [max_eq_left ha]
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha)
    rw [mul_div_cancel₀ _ hd']
    exact sub_nonneg.mpr (hsub hz)
  · rw [max_eq_right ha, sub_self, zero_mul]

/-- A source set to the left of a boundary has the projected-tilt heat bound,
with projection onto the corresponding left half-line of velocities. This is
the left exterior bound in repair KM-E13 for `Zf-bnd1.2`, serving `l2p-bnds`. -/
theorem integral_gaussianPDFReal_mul_exp_le_of_subset_Iic
    {d : ℝ≥0} (hd : d ≠ 0) (y a u : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Iic u) :
    let p := min (u / d) a
    IntegrableOn (fun z => gaussianPDFReal y d z * Real.exp (a * z)) s ∧
    (∫ z in s, gaussianPDFReal y d z * Real.exp (a * z)) ≤
      Real.exp (d * (a * p - p ^ 2 / 2) + p * y) := by
  have hd' : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hd
  apply integral_tilt_le hd y a _ hs
  intro z hz
  rcases le_total a (u / (d : ℝ)) with ha | ha
  · rw [min_eq_right ha, sub_self, zero_mul]
  · rw [min_eq_left ha]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
    rw [mul_div_cancel₀ _ hd']
    exact sub_nonpos.mpr (hsub hz)

end GaussianAnalysis
