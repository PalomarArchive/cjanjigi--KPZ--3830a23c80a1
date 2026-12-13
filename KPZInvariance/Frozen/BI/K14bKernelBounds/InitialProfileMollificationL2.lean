-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialProfile_mollification_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (y : ℝ) :
    MemLp (fun ω => initialProfile (S.B ω) 0 y) 2 P ∧
    Integrable (fun ω => (initialProfile (S.B ω) 0 y) ^ 2) P ∧
    (∫ ω, (initialProfile (S.B ω) 0 y) ^ 2 ∂P) ≤ Real.exp (2 * |y|) ∧
    (∀ ε : {a : ℝ // 0 < a},
      MemLp (fun ω => mollifiedInitialProfile φ ε (S.B ω) y) 2 P ∧
      Integrable (fun ω => (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2) P ∧
      (∫ ω, (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2 ∂P) ≤
        Real.exp (2 * |y|)) ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      eLpNorm (fun ω => mollifiedInitialProfile φ ε (S.B ω) y -
        initialProfile (S.B ω) 0 y) 2 P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialProfile_mollification_L2_provider P S φ y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
