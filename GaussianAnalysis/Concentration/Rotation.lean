module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C0

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.Rotation`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C1)
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem map_cos_sin_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (θ : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map
      (fun p => Real.cos θ • p.1 + Real.sin θ • p.2) = stdGaussian E := by
  have hrot := IsGaussian.map_rotation_eq_self (μ := stdGaussian E)
    (by simpa only [id_eq] using (integral_id_stdGaussian (E := E))) θ
  calc
    _ = (((stdGaussian E).prod (stdGaussian E)).map
        (ContinuousLinearMap.rotation θ)).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by rw [hrot, Measure.map_fst_prod]; simp

end GaussianAnalysis
end

