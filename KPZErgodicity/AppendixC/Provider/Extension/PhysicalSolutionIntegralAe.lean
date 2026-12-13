module

public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionRegularAe
public import GreensCDRP.Chaos.Positivity.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.GaussianAdapters.HeatKernel

/-! Real integral conversion of the positive finite physical solution in `NEind`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `NEind`; companion `prop:IC:1`, `thm:rnreg`: the real superposition integrand
is integrable, and its integral agrees with the positive finite extended formula. -/
theorem physical_solution_integral_ae_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ S (f : Profile) t (h : S < t) x,
      Integrable (fun y => GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y) ∧
      0 < physicalSolution M S ⟨t, h.le⟩ ω f x ∧
      physicalSolution M S ⟨t, h.le⟩ ω f x < ∞ ∧
      (physicalSolution M S ⟨t, h.le⟩ ω f x).toReal =
        ∫ y, GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y := by
  let := M.isProbability
  -- Work on the simultaneous regularity and Green positivity events.
  filter_upwards [physical_solution_regular_ae_provider M,
    GreensCDRP.isRnField_ae_positive
      Ω M.probability M.noise M.whiteNoise M.green M.rnField] with ω hreg hgreen
  intro S f t h x
  have hfinite := (hreg S f).1 ⟨t, h.le⟩ |>.1 x
  have hpos (y : ℝ) : 0 < GreensCDRP.greenFunction (M.green ω) 1 S y t x h := by
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr h) _)
      (hgreen S y t x 1 h.le)
  have hc : Continuous fun y : ℝ => (M.green ω) (⟨(S, y, t, x), h.le⟩, (1 : ℝ)) :=
    (M.green ω).continuous.comp
      (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_const)
  have hm : Measurable fun y => GreensCDRP.greenFunction (M.green ω) 1 S y t x h :=
    (GreensCDRP.measurable_heat.comp (f := fun y : ℝ => (t - S, x - y))
      (by fun_prop)).mul hc.measurable
  have hf : Measurable f.1 := f.2.1.measurable
  have hn : 0 ≤ᵐ[volume] fun y => GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y :=
    Eventually.of_forall fun y => mul_nonneg (hpos y).le (f.2.2.1 y).le
  -- Expand the positive-duration branch and move the density inside the integral.
  have heq : physicalSolution M S ⟨t, h.le⟩ ω f x =
      ∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y) := by
    unfold physicalSolution
    rw [dite_eq_left h]
    refine (lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
      hm.ennreal_ofReal).trans (lintegral_congr fun y => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (f.2.2.1 y).le, mul_comm]
  -- Finiteness gives real integrability; nonnegativity identifies the real integral.
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hm.mul hf).aestronglyMeasurable hn).mp (heq ▸ hfinite.2.ne)
  refine ⟨hi, hfinite.1, hfinite.2, ?_⟩
  rw [heq, integral_eq_lintegral_of_nonneg_ae hn (hm.mul hf).aestronglyMeasurable]

end KPZErgodicity.AppendixCExtension

end
