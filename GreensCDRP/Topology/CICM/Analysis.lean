module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib
import GreensCDRP.MeasureTheory.GaussianWeight

/-!
# Densities on the real line

Helper item Q16 of the Run 028 ICM/CICM blueprint (revision 2, module J). Integrals and
integrability against `volume.withDensity (ofReal ∘ f)` for continuous nonnegative `f`, and
convergence of `∫ ψ f_n` for compactly supported continuous `ψ` under locally uniform convergence.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- J1: integrating against the density measure is integrating against `f · volume`. -/
theorem integral_withDensity_ofReal {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (g : ℝ → ℝ) :
    ∫ y, g y ∂(volume.withDensity fun y => ENNReal.ofReal (f y)) = ∫ y, g y * f y := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  congr 1
  funext y
  rw [ENNReal.toReal_ofReal (h0 y), smul_eq_mul, mul_comm]

/-- J2: integrability against the density measure is integrability of `g f`. -/
theorem integrable_withDensity_ofReal_iff {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} :
    Integrable g (volume.withDensity fun y => ENNReal.ofReal (f y)) ↔
      Integrable fun y => g y * f y := by
  rw [integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h0 _), smul_eq_mul, mul_comm]

/-- J3: uniform convergence on every window gives convergence of `∫ ψ f_n` for compact tests. -/
theorem tendsto_integral_mul_of_tendstoUniformlyOn {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hF : Continuous F)
    (hu : ∀ m : ℕ, TendstoUniformlyOn f F atTop (Set.Icc (-(m + 1 : ℝ)) (m + 1)))
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ y, ψ y * f n y) atTop (𝓝 (∫ y, ψ y * F y)) := by
  have hint (n : ℕ) : Integrable (fun y => ψ y * f n y) :=
    (hψc.mul (hf n)).integrable_of_hasCompactSupport hψs.mul_right
  have hintF : Integrable (fun y => ψ y * F y) :=
    (hψc.mul hF).integrable_of_hasCompactSupport hψs.mul_right
  have hintψ : Integrable (fun y => |ψ y|) :=
    hψc.abs.integrable_of_hasCompactSupport hψs.abs
  obtain ⟨m, hm⟩ := exists_nat_subset_Icc_succ hψs.isCompact
  apply Metric.tendsto_atTop.2
  intro ε hε
  let I : ℝ := ∫ y, |ψ y|
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg (ψ y))
  have hI1 : 0 < I + 1 := by linarith
  let δ : ℝ := ε / (I + 1)
  have hδ : 0 < δ := div_pos hε hI1
  have hδε : δ * (I + 1) = ε := div_mul_cancel₀ ε hI1.ne'
  have hsmall : δ * I < ε := by nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 (hu m)) δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hbound : ∀ y, |ψ y * f n y - ψ y * F y| ≤ δ * |ψ y| := by
    intro y
    by_cases hy : y ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1)
    · have hyδ : |f n y - F y| ≤ δ := by
        have hd := (hN n hn y hy).le
        simpa only [dist_comm, Real.dist_eq] using hd
      rw [← mul_sub, abs_mul, mul_comm δ]
      exact mul_le_mul_of_nonneg_left hyδ (abs_nonneg (ψ y))
    · have hz : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hy (hm hs))
      simp only [hz, zero_mul, sub_self, abs_zero, mul_zero, le_refl]
  rw [Real.dist_eq, ← integral_sub (hint n) hintF]
  calc
    |∫ y, ψ y * f n y - ψ y * F y| ≤ δ * I := by
      have hb := norm_integral_le_of_norm_le
        (f := fun y => ψ y * f n y - ψ y * F y) (hintψ.const_mul δ)
        (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hbound y))
      simpa only [Real.norm_eq_abs, integral_const_mul] using hb
    _ < ε := hsmall

end GreensCDRP

end
