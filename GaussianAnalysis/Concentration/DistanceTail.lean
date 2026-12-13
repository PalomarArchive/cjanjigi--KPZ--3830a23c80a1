module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import GaussianAnalysis.Concentration.Lipschitz
import GaussianAnalysis.Concentration.MeanDistance
import GaussianAnalysis.Concentration.TailAlgebra
import Mathlib.Tactic

/-!
# Gaussian distance tails

Distance tail bounds from Gaussian Lipschitz concentration and mean distance.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C2)
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem stdGaussian_infDist_ge_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Set E) (c u : ℝ) (hc : 0 < c)
    (hA : c ≤ (stdGaussian E).real A) (hu : 0 < u) :
    (stdGaussian E) {x | u + Real.sqrt (2 * Real.log (1 / c)) ≤ infDist x A} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
  have hsg : HasSubgaussianMGF
      (fun x => infDist x A - ∫ y, infDist y A ∂stdGaussian E) 1 (stdGaussian E) := by
    simpa only [one_pow] using
      (stdGaussian_hasSubgaussianMGF_of_lipschitz
        (fun x => infDist x A) 1 (lipschitz_infDist_pt A)).2
  have hmean := (stdGaussian_mean_infDist_le A c hc hA).2
  have ht := shifted_tail_of_subgaussian hsg hmean (le_of_lt hu)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ht

theorem stdGaussian_infDist_gt_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Set E) (c u : ℝ) (hc : 0 < c)
    (hA : c ≤ (stdGaussian E).real A) (hu : 0 < u) :
    (stdGaussian E) {x | u + Real.sqrt (2 * Real.log (1 / c)) < infDist x A} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
  have hsubset : {x : E | u + Real.sqrt (2 * Real.log (1 / c)) < infDist x A} ⊆
      {x : E | u + Real.sqrt (2 * Real.log (1 / c)) ≤ infDist x A} := by
    intro x hx
    change u + Real.sqrt (2 * Real.log (1 / c)) < infDist x A at hx
    change u + Real.sqrt (2 * Real.log (1 / c)) ≤ infDist x A
    exact le_of_lt hx
  exact (measure_mono hsubset).trans
    (stdGaussian_infDist_ge_le A c u hc hA hu)

end GaussianAnalysis
end
