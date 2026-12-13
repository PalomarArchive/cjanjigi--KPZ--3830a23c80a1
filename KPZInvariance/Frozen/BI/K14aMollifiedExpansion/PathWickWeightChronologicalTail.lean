-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem pathWickWeight_chronological_tail
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0)
    (G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (hG : ∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
      pathChronologicalKernel φ ε s T X n) :
    (∀ (N : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)),
      MemLp (fun ω => pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) 2 P ∧
      Integrable (fun ω => (pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) ^ 2) P ∧
      (∫ ω, (pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) ^ 2 ∂P) =
        ∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
          (Nat.factorial (N + 1 + j) : ℝ)) ∧
    Tendsto (fun N : ℕ => Real.sqrt
      (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
        (Nat.factorial (N + 1 + j) : ℝ))) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathWickWeight_chronological_tail_provider P W hW b I hI φ ε s T G hG
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
