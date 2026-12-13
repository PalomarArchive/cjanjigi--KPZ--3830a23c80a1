module

public import GaussianAnalysis.HeatKernel.DensityConvolution
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Topology.ICM.Basic

/-! Paper heat adapter for the deterministic Gaussian density convolution. -/
@[expose] public section
namespace GreensCDRP
open MeasureTheory

/-- Heat-kernel convolution, including integrability, used in `lem:ChaKol`. -/
theorem integral_heat_mul_heat (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    Integrable (fun z : ℝ => heat a (x - z) * heat b (z - y)) ∧
    (∫ z : ℝ, heat a (x - z) * heat b (z - y)) = heat (a + b) (x - y) := by
  have hadd : NNReal.mk a ha.le + NNReal.mk b hb.le =
      NNReal.mk (a + b) (add_pos ha hb).le := by
    apply NNReal.eq
    rw [NNReal.coe_add]
    rfl
  simpa only [heat_eq_centered_gaussianPDFReal ha, heat_eq_centered_gaussianPDFReal hb,
    heat_eq_centered_gaussianPDFReal (add_pos ha hb), hadd] using
      GaussianAnalysis.gaussianPDFReal_convolution (NNReal.mk a ha.le)
        (NNReal.mk b hb.le) ha hb x y

namespace HeatKernel

/-- The heat kernel is integrable against ICM initial data, as used in `lem:uniq`. -/
theorem integrable_heat_of_mem_icm {X : Measure ℝ} (hX : X ∈ icm) {u : ℝ} (hu : 0 < u)
    (x : ℝ) : Integrable (fun z => heat u (x - z)) X := by
  -- The ICM Gaussian moment controls the translated heat kernel.
  have hi := (integrable_exp_of_mem_icm_union_zero (Or.inl hX)
    (by positivity : (0 : ℝ) < 1 / (4 * u))).const_mul
      ((Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)))
  refine hi.mono' ((continuous_heat_space u).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (heat_nonneg _ _)]
  exact heat_le_gaussian_weight hu x z

end HeatKernel

end GreensCDRP
end
