module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import GaussianAnalysis.Concentration.DistanceTail
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C9

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.HasLaw`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C2), for an arbitrary set A (audit option)
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem gaussian_infDist_gt_le_of_hasLaw {E : Type*} {Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → E) (b : E)
    (hG : HasLaw (fun ω => G ω - b) (stdGaussian E) P)
    (A : Set E) (c u : ℝ) (hc : 0 < c)
    (hmass : c ≤ P.real {ω | G ω ∈ A}) (hu : 0 < u) :
    P {ω | u + Real.sqrt (2 * Real.log (1 / c)) < infDist (G ω) A} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let B : Set E := (fun x => x + b) ⁻¹' A
  -- Outer mass transport through a measurable hull of the translated set.
  have hmass' : c ≤ (stdGaussian E).real B := by
    have hsub : {ω | G ω ∈ A} ⊆ {ω | G ω - b ∈ toMeasurable (stdGaussian E) B} := by
      intro ω hω
      change G ω ∈ A at hω
      apply subset_toMeasurable
      change (G ω - b) + b ∈ A
      simpa only [sub_add_cancel] using hω
    have he := hG.measureReal_eq (p := fun x => x ∈ toMeasurable (stdGaussian E) B)
      (measurableSet_toMeasurable _ _)
    simp only [Set.ofPred_mem_eq] at he
    calc c ≤ P.real {ω | G ω ∈ A} := hmass
      _ ≤ P.real {ω | G ω - b ∈ toMeasurable (stdGaussian E) B} := measureReal_mono hsub
      _ = (stdGaussian E).real B := by
        rw [he, Measure.real, Measure.real, measure_toMeasurable]
  have himage : (fun x : E => x + b) '' B = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨x - b, ?_, sub_add_cancel x b⟩
      change (x - b) + b ∈ A
      simpa only [sub_add_cancel] using hx
  have hiso : Isometry (fun x : E => x + b) :=
    Isometry.of_dist_eq (fun x y => by simp [dist_eq_norm])
  have hdist (x : E) : infDist (x - b) B = infDist x A := by
    simpa only [sub_add_cancel, himage] using
      (Metric.infDist_image (x := x - b) (t := B) hiso).symm
  have ht := stdGaussian_infDist_gt_le B c u hc hmass' hu
  have he := hG.measure_eq
    (p := fun x => u + Real.sqrt (2 * Real.log (1 / c)) < infDist x B)
    (measurableSet_lt measurable_const (continuous_infDist_pt B).measurable)
  rw [← he] at ht
  simpa only [hdist] using ht

end GaussianAnalysis
end
