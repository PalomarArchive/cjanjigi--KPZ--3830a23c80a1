-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionRepresentative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem convolveSpatialL2_initialChaosKernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ)
    (F : RandomInitialKernelL2 P n)
    (hF : ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
      ∂(P.prod volume).prod volume,
      ∃ hb : Integrable (fun y =>
        GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, q.2 i)) *
          mollifiedInitialProfile φ ε (S.B q.1.1) y),
        F q = initialChaosKernel n s T x
          (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb) :
    ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
      ∂(P.prod volume).prod volume,
      ∃ hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
        GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, u i)) *
          mollifiedInitialProfile φ ε (S.B q.1.1) y),
      ∃ hc : Integrable (fun u : Fin n → ℝ =>
        initialChaosKernel n s T x (mollifiedInitialProfile φ ε (S.B q.1.1))
          q.1.2 u (hb u) * ∏ i, φ.rescale ε (u i - q.2 i)),
      φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε F q =
        mollifiedInitialChaosKernel φ ε n s T x
          (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb hc :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.convolveSpatialL2_initialChaosKernel_provider P S φ ε n s T x F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
