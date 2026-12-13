module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GaussianAnalysis.HeatKernel.UniformApproximation
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Heat approximation for the boundary test in `thm:polyreg(iv)`. -/
public section
namespace GreensCDRP
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The heat approximate identity also applies to uniformly convergent compactly supported
continuous tests and moving centers, as used in `thm:polyreg(iv)`. -/
theorem tendsto_integral_heat_of_uniform_test
    (dn yn : ℕ → ℝ) (y : ℝ) (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hd : ∀ n, 0 < dn n) (hd0 : Tendsto dn atTop (𝓝 0))
    (hy : Tendsto yn atTop (𝓝 y))
    (hfn : ∀ n, Continuous (fn n) ∧ HasCompactSupport (fn n))
    (hf : Continuous f ∧ HasCompactSupport f) (hu : TendstoUniformly fn f atTop) :
    (∀ n, Integrable (fun u => fn n u * heat (dn n) (u - yn n)) volume) ∧
      Tendsto (fun n => ∫ u, fn n u * heat (dn n) (u - yn n)) atTop (𝓝 (f y)) := by
  let τ : ℕ → ℝ≥0 := fun n => NNReal.mk (dn n) (hd n).le
  have hτ : ∀ n, 0 < τ n := fun n => hd n
  have hheat : ∀ n u, heat (dn n) (u - yn n) = gaussianPDFReal (yn n) (τ n) u := by
    intro n u
    rw [heat_eq_centered_gaussianPDFReal (hd n)]
    unfold gaussianPDFReal
    simp only [sub_zero]
    rfl
  -- Compact support supplies integrability of every test against the heat density.
  have hint : ∀ (g : ℝ → ℝ), Continuous g → HasCompactSupport g → ∀ n,
      Integrable (fun u => g u * heat (dn n) (u - yn n)) volume := by
    intro g hg hgc n
    obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
    simpa only [hheat, mul_comm] using
      (integrable_gaussianPDFReal (yn n) (τ n)).mul_bdd hg.aestronglyMeasurable
        (ae_of_all _ hM)
  have hni := fun n => hint (fn n) (hfn n).1 (hfn n).2 n
  have hfi := hint f hf.1 hf.2
  refine ⟨hni, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  -- The accepted Gaussian approximation is uniform in the moving center.
  obtain ⟨δ, hδ, happ⟩ :=
    (GaussianAnalysis.gaussianPDFReal_approximate_identity f hf.1 hf.2).2 (ε / 3) he
  have hsmall : ∀ᶠ n in atTop, dn n < δ := hd0.eventually (gt_mem_nhds hδ)
  have hunif := (Metric.tendstoUniformly_iff.mp hu) (ε / 3) he
  have hcenter := (Metric.tendsto_atTop.mp (hf.1.tendsto y |>.comp hy)) (ε / 3) he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hunif)
  obtain ⟨K, hK⟩ := hcenter
  refine ⟨max N K, fun n hn => ?_⟩
  obtain ⟨hnd, hnu⟩ := hN n (le_trans (le_max_left N K) hn)
  have hfixed : |(∫ u, f u * heat (dn n) (u - yn n)) - f (yn n)| < ε / 3 := by
    simpa only [heat_eq_centered_gaussianPDFReal (hd n), τ, mul_comm] using
      (happ (τ n) (hτ n) hnd (yn n)).2
  -- The varying-test error is bounded by the uniform error times heat mass one.
  have herr : |(∫ u, fn n u * heat (dn n) (u - yn n)) -
      (∫ u, f u * heat (dn n) (u - yn n))| ≤ ε / 3 := by
    rw [← integral_sub (hni n) (hfi n), ← Real.norm_eq_abs]
    have hb := norm_integral_le_of_norm_le
      ((integrable_gaussianPDFReal (yn n) (τ n)).const_mul (ε / 3))
      (ae_of_all volume fun u => show
        ‖fn n u * heat (dn n) (u - yn n) - f u * heat (dn n) (u - yn n)‖ ≤
          ε / 3 * gaussianPDFReal (yn n) (τ n) u from by
        rw [← sub_mul, norm_mul, hheat]
        simp only [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using (hnu u).le)
          (gaussianPDFReal_nonneg _ _ _))
    simpa only [integral_const_mul, integral_gaussianPDFReal_eq_one _ (ne_of_gt (hτ n)),
      mul_one] using hb
  have hc : |f (yn n) - f y| < ε / 3 := by
    simpa only [Real.dist_eq, Function.comp_apply] using hK n (le_trans (le_max_right N K) hn)
  rw [Real.dist_eq]
  calc
    _ ≤ |(∫ u, fn n u * heat (dn n) (u - yn n)) -
        (∫ u, f u * heat (dn n) (u - yn n))| +
        |(∫ u, f u * heat (dn n) (u - yn n)) - f (yn n)| + |f (yn n) - f y| := by
      have h₁ := abs_sub_le (∫ u, fn n u * heat (dn n) (u - yn n))
        (∫ u, f u * heat (dn n) (u - yn n)) (f y)
      have h₂ := abs_sub_le (∫ u, f u * heat (dn n) (u - yn n)) (f (yn n)) (f y)
      linarith only [h₁, h₂]
    _ < ε := by linarith only [herr, hfixed, hc]

end GreensCDRP
end
