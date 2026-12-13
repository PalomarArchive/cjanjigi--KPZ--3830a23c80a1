-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.GreenIdentificationAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem greenChaosNormFactor_summable (T : {a : ℝ // 0 < a}) (x : ℝ) :
    greenChaosNormFactor T 0 = 1 ∧
    (∀ n, 0 < greenChaosNormFactor T n) ∧
    Summable (greenChaosNormFactor T) ∧
    (∀ n, Integrable (fun y : ℝ =>
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n)) ∧
    Summable (fun n => ∫ y : ℝ,
      Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.greenChaosNormFactor_summable_provider T x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
