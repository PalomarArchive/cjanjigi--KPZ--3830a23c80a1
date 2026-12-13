module
public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 080 intake: ga_W3

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Isonormal.MeasurePreserving`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-W), in the general form of the audit fix (isonormal processes over any inner-product space)
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

universe u

theorem isIsonormalProcess_comp_measurePreserving {H Ω Ω' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P)
    {W : H → Ω → ℝ} (hW : IsIsonormalProcess P W) :
    IsIsonormalProcess P' (fun f ω => W f (φ ω)) := by
  obtain ⟨hmeas, hG, hmean, hlin, hcov⟩ := hW
  refine ⟨fun f => (hmeas f).comp hφ.measurable, ⟨fun I => ?_⟩, fun f => ⟨?_, ?_⟩,
    fun a b f g => hφ.quasiMeasurePreserving.ae (hlin a b f g), fun f g => ⟨?_, ?_⟩⟩
  · have hY : Measurable (fun ω => I.restrict (W · ω)) :=
      Measurable.of_eval (fun i => hmeas i)
    have hmap : P'.map (fun ω => I.restrict (fun f => W f (φ ω))) =
        P.map (fun ω => I.restrict (W · ω)) := by
      rw [← hφ.map_eq, Measure.map_map hY hφ.measurable]
      rfl
    refine ⟨(hY.comp hφ.measurable).aemeasurable, ?_⟩
    rw [hmap]
    exact (hG.hasGaussianLaw I).isGaussian_map
  · exact hφ.integrable_comp_of_integrable (hmean f).1
  · calc ∫ ω, W f (φ ω) ∂P' = ∫ x, W f x ∂(P'.map φ) :=
          (integral_map hφ.measurable.aemeasurable
            (by rw [hφ.map_eq]; exact (hmeas f).aestronglyMeasurable)).symm
      _ = ∫ x, W f x ∂P := by rw [hφ.map_eq]
      _ = 0 := (hmean f).2
  · exact hφ.integrable_comp_of_integrable (hcov f g).1
  · calc ∫ ω, W f (φ ω) * W g (φ ω) ∂P' = ∫ x, W f x * W g x ∂(P'.map φ) :=
          (integral_map hφ.measurable.aemeasurable
            (by rw [hφ.map_eq]; exact ((hmeas f).mul (hmeas g)).aestronglyMeasurable)).symm
      _ = ∫ x, W f x * W g x ∂P := by rw [hφ.map_eq]
      _ = inner ℝ f g := (hcov f g).2

theorem exists_isIsonormalProcess_in_universe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (W₀ : H → Ω₀ → ℝ) (hW₀ : IsIsonormalProcess P₀ W₀) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIsonormalProcess P W := by
  have hP₀ : IsProbabilityMeasure P₀ := by
    obtain ⟨-, hG, -⟩ := hW₀
    exact hG.isProbabilityMeasure
  have hφ : MeasurePreserving (ULift.down : ULift.{u} Ω₀ → Ω₀) (P₀.map ULift.up) P₀ := by
    refine ⟨measurable_down, ?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  exact ⟨ULift.{u} Ω₀, inferInstance, P₀.map ULift.up, fun f ω => W₀ f ω.down,
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hP₀,
    isIsonormalProcess_comp_measurePreserving hφ hW₀⟩

end GaussianAnalysis
end
