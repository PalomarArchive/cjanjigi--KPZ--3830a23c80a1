module

public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import GreensCDRP.Convergence.PartitionKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Test integrals of the measure evolutions

At a positive gap, testing an evolved measure is testing the original kernel against a
second measure with the test as density. On the diagonal the output measure is the input
measure. This is the formula used in arXiv:2208.11255v3, lines 1543–1554.
-/

public section

namespace GreensCDRP

open MeasureTheory Topology
open scoped ENNReal

theorem measurePartition_eq_lintegral_terminalSuperposition (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ) [SFinite μ] [SFinite ζ] :
    measureToMeasurePartitionFunction z β s t h μ ζ = ∫⁻ y, terminalSuperposition z β s t y h ζ ∂μ := by
  unfold measureToMeasurePartitionFunction superposition terminalSuperposition
  exact lintegral_lintegral_swap (f := fun x y =>
    ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)))
    (continuous_heat_mul_rnField_space z s t β h).measurable.ennreal_ofReal.aemeasurable

theorem measurePartition_dirac_terminal (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t x : ℝ) (h : s < t) (μ : Measure ℝ) :
    measureToMeasurePartitionFunction z β s t h μ (Measure.dirac x) = superposition z β s t x h μ := by
  unfold measureToMeasurePartitionFunction
  rw [lintegral_dirac]

theorem measurePartition_dirac_initial (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t y : ℝ) (h : s < t) (ζ : Measure ℝ) [SFinite ζ] :
    measureToMeasurePartitionFunction z β s t h (Measure.dirac y) ζ = terminalSuperposition z β s t y h ζ := by
  rw [measurePartition_eq_lintegral_terminalSuperposition, lintegral_dirac]

private theorem integral_withDensity_eq_mul_readout {F : ℝ → ℝ≥0∞} (hFm : Measurable F)
    (hFf : ∀ x, F x < ∞) {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂volume.withDensity F) =
      (∫⁻ x, F x ∂volume.withDensity (fun x => ENNReal.ofReal (f x))).toReal := by
  rw [integral_withDensity_eq_integral_toReal_smul hFm (ae_of_all _ hFf),
    lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hFm]
  have hm : Measurable (fun x => ENNReal.ofReal (f x) * F x) := hfm.ennreal_ofReal.mul hFm
  simp only [Pi.mul_apply]
  rw [← integral_toReal hm.aemeasurable
    (ae_of_all _ fun x => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFf x))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 _), smul_eq_mul, mul_comm]

theorem integrals_measureEvolution_eq_measurePartition (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t : ℝ) (h : s < t) (μ : Measure ℝ) [SFinite μ]
    (f : ℝ → ℝ) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hFin : ∀ x, superposition z β s t x h μ < ∞ ∧ terminalSuperposition z β s t x h μ < ∞) :
    let st : {st : ℝ × ℝ // st.1 ≤ st.2} := ⟨(s, t), h.le⟩
    let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
    (∫ x, f x ∂initialMeasureEvolution z β μ st) = (measureToMeasurePartitionFunction z β s t h μ ν).toReal ∧
    (∫ x, f x ∂terminalMeasureEvolution z β μ st) = (measureToMeasurePartitionFunction z β s t h ν μ).toReal := by
  let g (p : ℝ × ℝ) := ENNReal.ofReal (heat (t - s) (p.1 - p.2) * z (⟨(s, p.2, t, p.1), h.le⟩, β))
  have hg : Measurable g :=
    (continuous_heat_mul_rnField_space z s t β h).measurable.ennreal_ofReal
  let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have initMeas : Measurable (fun x => superposition z β s t x h μ) := hg.lintegral_prod_right'
  have termMeas : Measurable (fun x => terminalSuperposition z β s t x h μ) := hg.lintegral_prod_left'
  constructor
  · change (∫ x, f x ∂initialMeasureEvolution z β μ ⟨(s, t), h.le⟩) =
      (measureToMeasurePartitionFunction z β s t h μ ν).toReal
    rw [initialMeasureEvolution, dite_eq_left h]
    exact integral_withDensity_eq_mul_readout initMeas (fun x => (hFin x).1) hfm hf0
  · change (∫ x, f x ∂terminalMeasureEvolution z β μ ⟨(s, t), h.le⟩) =
      (measureToMeasurePartitionFunction z β s t h ν μ).toReal
    have : SFinite ν := by dsimp [ν]; infer_instance
    rw [terminalMeasureEvolution, dite_eq_left h, measurePartition_eq_lintegral_terminalSuperposition]
    exact integral_withDensity_eq_mul_readout termMeas (fun x => (hFin x).2) hfm hf0

end GreensCDRP
end
