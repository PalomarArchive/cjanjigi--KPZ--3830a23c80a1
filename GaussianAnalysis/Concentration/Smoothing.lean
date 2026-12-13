module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C4

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.Smoothing`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C1), without the unused Hessian bound (audit fix); calibration written in the audit
-/

open scoped InnerProductSpace ContDiff

public section
namespace GaussianAnalysis

theorem exists_smooth_bounded_lipschitz_approx {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hlip : LipschitzWith 1 f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith 1 g ∧
      (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨C, hC⟩ := hb
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.volume
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ψ : E → ℝ := φ.normed μ
  have hψ0 : ∀ x, 0 ≤ ψ x := φ.nonneg_normed
  have hψi : MeasureTheory.Integrable ψ μ := φ.integrable_normed
  have hψ1 : ∫ x, ψ x ∂μ = 1 := φ.integral_normed
  have hfc : Continuous f := hlip.continuous
  have hint : ∀ x, MeasureTheory.Integrable (fun t => ψ t * f (x - t)) μ := fun x =>
    hψi.mul_bdd (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hC _)
  let g : E → ℝ := MeasureTheory.convolution ψ f (ContinuousLinearMap.lsmul ℝ ℝ) μ
  have hg : ∀ x, g x = ∫ t, ψ t * f (x - t) ∂μ := fun x => by
    simp only [g, MeasureTheory.convolution_lsmul, smul_eq_mul]
  refine ⟨g, ?_, ?_, ⟨C, fun x => ?_⟩, fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hfc.locallyIntegrable
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hg, hg, ← MeasureTheory.integral_sub (hint x) (hint y), NNReal.coe_one, one_mul]
    have hbd : ∀ t, ‖ψ t * f (x - t) - ψ t * f (y - t)‖ ≤ ψ t * dist x y := by
      intro t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψ0 t), ← dist_eq_norm]
      refine mul_le_mul_of_nonneg_left ?_ (hψ0 t)
      calc dist (f (x - t)) (f (y - t)) ≤ (1 : NNReal) * dist (x - t) (y - t) :=
            hlip.dist_le_mul _ _
        _ = dist x y := by rw [NNReal.coe_one, one_mul, dist_sub_right]
    calc |∫ t, ψ t * f (x - t) - ψ t * f (y - t) ∂μ|
        ≤ ∫ t, ψ t * dist x y ∂μ := by
          rw [← Real.norm_eq_abs]
          exact MeasureTheory.norm_integral_le_of_norm_le (hψi.mul_const _) (MeasureTheory.ae_of_all _ hbd)
      _ = dist x y := by rw [MeasureTheory.integral_mul_const, hψ1, one_mul]
  · rw [hg]
    calc |∫ t, ψ t * f (x - t) ∂μ| ≤ ∫ t, ψ t * C ∂μ := by
          rw [← Real.norm_eq_abs]
          refine MeasureTheory.norm_integral_le_of_norm_le (hψi.mul_const _) (MeasureTheory.ae_of_all _ fun t => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hψ0 t), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC _) (hψ0 t)
      _ = C := by rw [MeasureTheory.integral_mul_const, hψ1, one_mul]
  · have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := ε)
      hfc.aestronglyMeasurable (fun y hy => by
        calc dist (f y) (f x) ≤ (1 : NNReal) * dist y x := hlip.dist_le_mul _ _
          _ = dist y x := by rw [NNReal.coe_one, one_mul]
          _ ≤ ε := le_of_lt (Metric.mem_ball.mp hy))
    rw [Real.dist_eq] at h
    exact h

end GaussianAnalysis
end
