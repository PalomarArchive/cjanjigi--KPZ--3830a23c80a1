-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_initial_chaos_kernels (T : {a : ℝ // 0 < a}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S : Setting P) (φ : GaussianAnalysis.RealMollifier) (s : ℝ),
      ∃ (K : (x : ℝ) → (n : ℕ) → RandomInitialKernelL2 P n)
        (Kε : {a : ℝ // 0 < a} → (x : ℝ) → (n : ℕ) → RandomInitialKernelL2 P n),
      ∀ (x : ℝ) (n : ℕ),
        (∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
          ∂(P.prod volume).prod volume,
          ∃ hb : Integrable (fun y =>
            GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, q.2 i)) *
              initialProfile (S.B q.1.1) 0 y) (volume : Measure ℝ),
            K x n q = initialChaosKernel n s T x
              (initialProfile (S.B q.1.1) 0) q.1.2 q.2 hb) ∧
        (∀ ε : {a : ℝ // 0 < a},
          ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
            ∂(P.prod volume).prod volume,
          ∃ hb : Integrable (fun y =>
            GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, q.2 i)) *
              mollifiedInitialProfile φ ε (S.B q.1.1) y) (volume : Measure ℝ),
            Kε ε x n q = initialChaosKernel n s T x
              (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb) ∧
        ‖K x n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant T n ∧
        (∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
          ‖Kε ε x n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant T n) ∧
        Tendsto (fun ε : {a : ℝ // 0 < a} => Kε ε x n)
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (K x n)) ∧
        (∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
          ‖φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε
            (Kε ε x n)‖ ^ 2 ≤
              C * Real.exp (2 * |x|) * initialChaosMajorant T n) ∧
        Tendsto (fun ε : {a : ℝ // 0 < a} =>
          φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε (Kε ε x n))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (K x n)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_initial_chaos_kernels_provider T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
