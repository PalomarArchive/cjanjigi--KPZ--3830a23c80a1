module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shear correlations of compactly supported functions

For continuous compactly supported functions `f, g` on the plane and a nonzero slope `ν`,
the product of `g` with `f` composed with the `n`-fold shear
`(x, y) ↦ (x, y + nν(x - s))` is integrable for every `n`, and its integral tends to zero
as `n → ∞`.

## Main results

* `tendsto_integral_shear_mul_zero`: integrability and decay of the shear correlations.

This is used in the compact-support step of the covariance calculation in the KPZ paper's
white-noise setting (`sec:WNsetting`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace GaussianAnalysis

/-- The shear correlation of two continuous compactly supported functions tends to zero
under iteration at any nonzero slope. This is the compact-support step in KPZ Appendix A
(`sec:WNsetting`, covariance calculation preceding the application of `prop:mixing`). -/
theorem tendsto_integral_shear_mul_zero
    (f g : (ℝ × ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (s ν : ℝ) (hν : ν ≠ 0) :
    (∀ n : ℕ, Integrable (fun q : ℝ × ℝ => f (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) * g q)
      volume) ∧
    Tendsto (fun n : ℕ => ∫ q : ℝ × ℝ, f (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) * g q)
      atTop (𝓝 (0 : ℝ)) := by
  let F (n : ℕ) (q : ℝ × ℝ) : ℝ := f (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) * g q
  have hIntegrable (n : ℕ) : Integrable (F n) volume := by
    have hShear : Continuous (fun q : ℝ × ℝ => (q.1, q.2 + (n : ℝ) * ν * (q.1 - s))) :=
      continuous_fst.prodMk
        (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
    have hSupport : HasCompactSupport (F n) := hgc.mul_left
    exact ((hf.comp hShear).mul hg).integrable_of_hasCompactSupport hSupport
  refine ⟨hIntegrable, ?_⟩
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  have hBoundIntegrable : Integrable (fun q : ℝ × ℝ => C * ‖g q‖) volume :=
    ((hg.integrable_of_hasCompactSupport hgc).norm).const_mul C
  have hBound (n : ℕ) : ∀ᵐ q : ℝ × ℝ ∂volume, ‖F n q‖ ≤ C * ‖g q‖ := by
    apply Eventually.of_forall
    intro q
    change ‖f (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) * g q‖ ≤ C * ‖g q‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hAway : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ s := by
    have hSingleton : ∀ᵐ t : ℝ ∂volume, t ≠ s := by
      simp [ae_iff]
    exact (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hSingleton
  have hCompact : IsCompact (tsupport f) := hfc
  obtain ⟨R, hR⟩ := hCompact.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hLimit : ∀ᵐ q : ℝ × ℝ ∂volume, Tendsto (fun n => F n q) atTop (𝓝 0) := by
    filter_upwards [hAway] with q hq
    have hSlope : 0 < ‖ν * (q.1 - s)‖ :=
      norm_pos_iff.mpr (mul_ne_zero hν (sub_ne_zero.mpr hq))
    have hDisplacement : Tendsto (fun n : ℕ => ‖(n : ℝ) * ν * (q.1 - s)‖) atTop atTop := by
      simpa only [mul_assoc, norm_mul, Real.norm_natCast] using
        (tendsto_natCast_atTop_atTop.atTop_mul_const hSlope)
    have hEventually : (fun n => F n q) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [hDisplacement.eventually (eventually_gt_atTop (R + ‖q.2‖))] with n hn
      have hTriangle : ‖(n : ℝ) * ν * (q.1 - s)‖ ≤
          ‖q.2 + (n : ℝ) * ν * (q.1 - s)‖ + ‖q.2‖ := by
        simpa only [add_sub_cancel_left] using
          (norm_sub_le (q.2 + (n : ℝ) * ν * (q.1 - s)) q.2)
      have hOutside : (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) ∉ tsupport f := by
        intro hmem
        exact (not_lt_of_ge (hR _ hmem)) ((add_lt_add_iff_right ‖q.2‖).mp (hn.trans_le hTriangle))
      change f (q.1, q.2 + (n : ℝ) * ν * (q.1 - s)) * g q = 0
      rw [image_eq_zero_of_notMem_tsupport hOutside, zero_mul]
    exact (tendsto_congr' hEventually).2 tendsto_const_nhds
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ)))
      (f := fun _ => (0 : ℝ)) (fun q => C * ‖g q‖)
      (fun n => (hIntegrable n).aestronglyMeasurable) hBoundIntegrable hBound hLimit)

end GaussianAnalysis
