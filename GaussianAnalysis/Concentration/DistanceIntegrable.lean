module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C6

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.DistanceIntegrable`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C2)
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem integrable_infDist_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : Set E) :
    Integrable (fun x => infDist x A) (stdGaussian E) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hiid : Integrable (fun x : E => x) (stdGaussian E) := IsGaussian.integrable_id
    have hi : Integrable (fun x : E => ‖x‖ + ‖a‖) (stdGaussian E) :=
      hiid.norm.add (integrable_const _)
    refine hi.mono' (continuous_infDist_pt A).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg infDist_nonneg]
    exact (infDist_le_dist_of_mem ha).trans (by
      rw [dist_eq_norm]
      exact norm_sub_le _ _)
  · simp only [Set.not_nonempty_iff_eq_empty.mp hA, infDist_empty]
    exact integrable_const _

end GaussianAnalysis
end

