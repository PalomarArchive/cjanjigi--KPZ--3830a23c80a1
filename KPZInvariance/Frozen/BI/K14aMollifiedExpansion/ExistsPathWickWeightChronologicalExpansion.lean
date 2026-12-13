-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_pathWickWeight_chronological_expansion
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) :
    ∃ (F G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) →
        Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
      (E : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P),
      (∀ n, Continuous (F n) ∧ Continuous (G n)) ∧
      (∀ n X, (F n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GaussianAnalysis.tensorKernel
          (fun _ : Fin n => frozenPathFunction s T (φ.rescale ε) X)) ∧
      (∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        pathChronologicalKernel φ ε s T X n) ∧
      (∀ X, (E X : Ω → ℝ) =ᵐ[P] pathWickWeight b W φ ε s T X) ∧
      (∀ n X, I n (F n X) = (Nat.factorial n : ℝ) • I n (G n X)) ∧
      (∀ X, (I 0 (F 0 X) : Ω → ℝ) =ᵐ[P] (fun _ => 1)) ∧
      (∀ X, (I 0 (G 0 X) : Ω → ℝ) =ᵐ[P] (fun _ => 1)) ∧
      (∀ n X, ‖I n (F n X)‖ ^ 2 =
        (Nat.factorial n : ℝ) * ((T : ℝ) * φ.covariance ε 0) ^ n) ∧
      (∀ n X, ‖I n (G n X)‖ ^ 2 =
        ((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ)) ∧
      (∀ X n j, n ≠ j → inner ℝ (I n (G n X)) (I j (G j X)) = 0) ∧
      (∀ X, Summable (fun n => ‖I n (G n X)‖)) ∧
      (∀ X, HasSum (fun n => I n (G n X)) (E X)) ∧
      (∀ X, HasSum (fun n => (Nat.factorial n : ℝ)⁻¹ • I n (F n X)) (E X)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_pathWickWeight_chronological_expansion_provider P W hW b I hI φ ε s T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
