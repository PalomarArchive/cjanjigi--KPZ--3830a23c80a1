module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import GaussianAnalysis.Concentration.Lipschitz
import GaussianAnalysis.Concentration.DistanceIntegrable
import GaussianAnalysis.Concentration.TailAlgebra
import Mathlib.Tactic

/-!
# Mean distance under a Gaussian measure

Gaussian concentration bounds the mean distance to a set of positive Gaussian measure. This
supplies the distance estimate used in `lem:mombd`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

/-- Gaussian concentration bounds the mean distance to a set of positive Gaussian measure. This
supplies the distance estimate used in `lem:mombd`. Source: `lem:mombd`. -/
theorem stdGaussian_mean_infDist_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Set E) (c : ℝ) (hc : 0 < c) (hA : c ≤ (stdGaussian E).real A) :
    Integrable (fun x => infDist x A) (stdGaussian E) ∧
    (∫ x, infDist x A ∂stdGaussian E) ≤ Real.sqrt (2 * Real.log (1 / c)) := by
  have hi := integrable_infDist_stdGaussian A
  have ha : 0 ≤ ∫ x, infDist x A ∂stdGaussian E :=
    integral_nonneg (fun _ => infDist_nonneg)
  have hsg : HasSubgaussianMGF
      (fun x => infDist x A - ∫ y, infDist y A ∂stdGaussian E) 1 (stdGaussian E) := by
    simpa only [one_pow] using
      (stdGaussian_hasSubgaussianMGF_of_lipschitz
        (fun x => infDist x A) 1 (lipschitz_infDist_pt A)).2
  have hsubset : A ⊆ {x | (∫ y, infDist y A ∂stdGaussian E) ≤
      -(infDist x A - ∫ y, infDist y A ∂stdGaussian E)} := by
    intro x hx
    change (∫ y, infDist y A ∂stdGaussian E) ≤
      -(infDist x A - ∫ y, infDist y A ∂stdGaussian E)
    rw [infDist_zero_of_mem hx]
    simp
  have hbound : c ≤ Real.exp (-(∫ y, infDist y A ∂stdGaussian E) ^ 2 / 2) :=
    hA.trans ((measureReal_mono hsubset).trans (by simpa using hsg.neg.measure_ge_le ha))
  exact ⟨hi, square_bound_from_exp hc hbound⟩

end GaussianAnalysis
end
