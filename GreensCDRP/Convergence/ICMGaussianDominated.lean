module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import GreensCDRP.Topology.ICM.Basic
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight

/-! Gaussian domination for the boundary integrals in `thm:polyreg`. -/

public section

namespace GreensCDRP

open Filter MeasureTheory Topology

/-- A quartic Gaussian envelope gives integrability and convergence of integrals against
fixed ICM data, as used in `thm:polyreg`(iii–iv). -/
theorem tendsto_icm_integral_of_gaussian_envelope
    (μ : ↥icm) (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (b C : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C)
    (hn : ∀ n, Measurable (fn n)) (hf : Measurable f)
    (hbound : ∀ n u, abs (fn n u) ≤
      C * ((1 + abs u ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2))))
    (hlim : ∀ u, Tendsto (fun n => fn n u) atTop (𝓝 (f u))) :
    (∀ n, Integrable (fn n) μ.1) ∧ Integrable f μ.1 ∧
      Tendsto (fun n => ∫ u, fn n u ∂μ.1) atTop (𝓝 (∫ u, f u ∂μ.1)) := by
  -- Absorb the quartic factor using half of the Gaussian exponent.
  have hgauss := integrable_exp_of_mem_icm_union_zero (Or.inl μ.2) (half_pos hb)
  have henv : Integrable
      (fun u : ℝ => C * ((1 + 8 / b ^ 2) * Real.exp (-(b / 2 * u ^ 2)))) μ.1 :=
    (hgauss.const_mul (1 + 8 / b ^ 2)).const_mul C
  have hdom (n : ℕ) (u : ℝ) :
      ‖fn n u‖ ≤ C * ((1 + 8 / b ^ 2) * Real.exp (-(b / 2 * u ^ 2))) :=
    (hbound n u).trans (mul_le_mul_of_nonneg_left
      (GaussianAnalysis.one_add_rpow_four_mul_exp_le hb u) hC)
  -- The same envelope bounds the pointwise limit.
  have hdomf (u : ℝ) :
      ‖f u‖ ≤ C * ((1 + 8 / b ^ 2) * Real.exp (-(b / 2 * u ^ 2))) :=
    le_of_tendsto (hlim u).norm (Eventually.of_forall fun n => hdom n u)
  -- Domination gives both integrability assertions and the integral limit.
  refine ⟨fun n => henv.mono' (hn n).aestronglyMeasurable
    (ae_of_all _ (hdom n)), henv.mono' hf.aestronglyMeasurable
    (ae_of_all _ hdomf), ?_⟩
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (hn n).aestronglyMeasurable) henv
    (fun n => ae_of_all _ (hdom n)) (ae_of_all _ hlim)

end GreensCDRP

end
