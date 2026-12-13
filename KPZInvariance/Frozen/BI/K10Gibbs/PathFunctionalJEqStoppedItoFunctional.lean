-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.Gibbs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_eq_stoppedItoFunctional
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    {T : ℝ≥0} (d : C(Iic T, ℝ)) (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} :=
      ⟨φ.covariancePrimitive ε,
        (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
    Integrable (fun v : Iic T => deriv (φ.covariance ε) (d v))
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) ∧
    Integrable (fun v : Iic T => deriv (deriv r.1) (d v))
      ((PathLaws.occupationTimeMeasure T).restrict {v | a < v ∧ v ≤ b.1}) ∧
    pathFunctionalJ φ ε d a b = PathLaws.stoppedItoFunctional r d a b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_eq_stoppedItoFunctional_provider φ ε d a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
