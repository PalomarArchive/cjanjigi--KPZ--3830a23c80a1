module

public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

open MeasureTheory

namespace GreensCDRP

/-- `ZZf`: Gaussian-integrable positive densities define admissible initial measures. -/
theorem she_initial_data_withDensity_mem_icm (f : ℝ → ℝ) (hf : she_initial_data f) :
    volume.withDensity (fun x => ENNReal.ofReal (f x)) ∈ icm := by
  refine ⟨?_, fun a ha => ?_⟩
  · intro hz
    have hz' := (withDensity_eq_zero_iff hf.1.ennreal_ofReal).mp hz
    have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False := by
      filter_upwards [hz'] with x hx
      exact (ENNReal.ofReal_pos.mpr (hf.2.1 x)).ne' hx
    have hzero : (volume : Measure ℝ) = 0 := by simpa using hfalse
    exact (NeZero.ne volume) hzero
  · rw [lintegral_withDensity_eq_lintegral_mul₀ hf.1.ennreal_ofReal
      (by fun_prop : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) volume)]
    have heq : (fun x : ℝ => ENNReal.ofReal (f x) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) =
        (fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f x)) := by
      funext x
      rw [← ENNReal.ofReal_mul (hf.2.1 x).le, mul_comm]
    change (∫⁻ x : ℝ, ENNReal.ofReal (f x) *
      ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) < ⊤
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
      (mul_pos (Real.exp_pos _) (hf.2.1 x)).le)).mp (hf.2.2 a ha).2

/-- `ZZf`: integrability against a density is integrability of the original product. -/
theorem she_initial_data_integrable_withDensity_iff (f : ℝ → ℝ)
    (hf : she_initial_data f) (g : ℝ → ℝ) :
    Integrable g (volume.withDensity (fun x => ENNReal.ofReal (f x))) ↔
      Integrable (fun x => g x * f x) := by
  rw [integrable_withDensity_iff_integrable_smul₀' hf.1.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.2.1 _).le, smul_eq_mul, mul_comm]

/-- `prop:IC:1`, `ZZf`: a positive finite superposition has the density solution value. -/
theorem she_solution_value_of_pos_finite (z : NormalizedGreenFunction)
    (β s t y : ℝ) (hst : s < t) (f : ℝ → ℝ) (hf : she_initial_data f)
    (hpos : ∀ x : ℝ, 0 < z (⟨(s, x, t, y), hst.le⟩, β))
    (hfin : superposition z β s t y hst
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) < ⊤) :
    she_solution_value z β s t y hst f
      (superposition z β s t y hst
        (volume.withDensity (fun x => ENNReal.ofReal (f x)))).toReal := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hμ := she_initial_data_withDensity_mem_icm f hf
  have hc : Continuous (fun x : ℝ => greenFunction z β s x t y hst) := by
    change Continuous (fun x : ℝ => heat (t - s) (y - x) *
      z (⟨(s, x, t, y), hst.le⟩, β))
    exact ((HeatKernel.continuous_heat_space (t - s)).comp
      (continuous_const.sub continuous_id)).mul (z.continuous.comp
        ((continuous_const.prodMk (continuous_id.prodMk
          (continuous_const.prodMk continuous_const))).subtype_mk
          (fun _ => hst.le) |>.prodMk continuous_const))
  have hp : ∀ x, 0 < greenFunction z β s x t y hst := fun x =>
    mul_pos (HeatKernel.heat_pos (sub_pos.mpr hst) _) (hpos x)
  have hpositive : 0 < superposition z β s t y hst μ := by
    change 0 < ∫⁻ x, ENNReal.ofReal (greenFunction z β s x t y hst) ∂μ
    rw [lintegral_pos_iff_support hc.measurable.ennreal_ofReal]
    have hsupp : Function.support (fun x =>
        ENNReal.ofReal (greenFunction z β s x t y hst)) = Set.univ :=
      Set.eq_univ_of_forall fun x => Function.mem_support.mpr
        (ENNReal.ofReal_pos.mpr (hp x)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr hμ.1
  have hi : Integrable (fun x => greenFunction z β s x t y hst) μ :=
    ⟨hc.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hp x).le)).mpr hfin⟩
  have heq : (superposition z β s t y hst μ).toReal =
      ∫ x, greenFunction z β s x t y hst * f x := by
    have heqμ : (superposition z β s t y hst μ).toReal =
        ∫ x, greenFunction z β s x t y hst ∂μ :=
      (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (hp x).le) hc.measurable.aestronglyMeasurable).symm
    rw [heqμ, integral_withDensity_eq_integral_toReal_smul₀ hf.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf.2.1 _).le, smul_eq_mul, mul_comm]
  exact ⟨hf, hpositive, hfin,
    (she_initial_data_integrable_withDensity_iff f hf _).mp hi,
    ENNReal.toReal_pos hpositive.ne' hfin.ne, rfl, heq⟩

end GreensCDRP

end
