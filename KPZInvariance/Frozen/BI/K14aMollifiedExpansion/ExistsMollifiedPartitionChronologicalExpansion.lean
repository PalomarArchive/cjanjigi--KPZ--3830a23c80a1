-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_mollifiedPartition_chronological_expansion
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (ν : StandardWienerLaw) (x : ℝ) :
    ∃ (G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) →
        Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
      (U : ℕ → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
      (L : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
      (K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
      (Q : ℕ → Lp ℝ 2 P) (Z : Lp ℝ 2 P),
      (∀ n, Continuous (G n)) ∧
      (∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        pathChronologicalKernel φ ε s T X n) ∧
      (∀ X, (L X : Ω → ℝ) =ᵐ[P] pathWeight S b φ ε s T X) ∧
      (∀ n X, (U n X : Ω → ℝ) =ᵐ[P] fun ω =>
        mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) *
          (I n (G n X) : Ω → ℝ) ω) ∧
      (∀ X, HasSum (fun n => U n X) (L X)) ∧
      (∀ n X, ‖U n X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| *
        Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))) ∧
      Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        Real.exp |X ⟨T, T.2, le_rfl⟩|) (referencePathLaw ν T x) ∧
      Integrable L (referencePathLaw ν T x) ∧
      (∀ n, Integrable (U n) (referencePathLaw ν T x)) ∧
      Z = (∫ X, L X ∂referencePathLaw ν T x) ∧
      (∀ n, Q n = ∫ X, U n X ∂referencePathLaw ν T x) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
          mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X)
          (referencePathLaw ν T x) ∧
        (K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω =
          ∫ X, mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X
            ∂referencePathLaw ν T x) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        ∃ hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
          GreensCDRP.rhoK n s y (s + T) x (fun i => ((z i).1, u i)) *
            mollifiedInitialProfile φ ε (S.B ω) y),
        ∃ hc : Integrable (fun u : Fin n → ℝ =>
          initialChaosKernel n s ⟨T, hT⟩ x (mollifiedInitialProfile φ ε (S.B ω))
            (fun i => (z i).1) u (hb u) * ∏ i, φ.rescale ε (u i - (z i).2)),
        ((K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω :
          (Fin n → ℝ × ℝ) → ℝ) z =
          mollifiedInitialChaosKernel φ ε n s ⟨T, hT⟩ x
            (mollifiedInitialProfile φ ε (S.B ω))
            (fun i => (z i).1) (fun i => (z i).2) hb hc) ∧
      (∀ n, ∃ hK : K n ∈ initialChronologicalKernelSpace P S.B n,
        ∀ J, IsInitialChaosAction P S.B I J → Q n = J n ⟨K n, hK⟩) ∧
      (∀ n, ‖Q n‖ ^ 2 = ‖K n‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (Q n) (Q j) = 0) ∧
      (∀ᵐ ω ∂P,
        ∃ hb : Integrable (fun y => GreensCDRP.heat (T : ℝ) (x - y) *
          mollifiedInitialProfile φ ε (S.B ω) y),
        (Q 0 : Ω → ℝ) ω =
          initialHeatAverage ⟨T, hT⟩ (mollifiedInitialProfile φ ε (S.B ω)) x hb) ∧
      (∀ᵐ ω ∂P,
        ω ∈ polymerDomain S b φ ε s T ν x ∧
        Integrable (fun X => pathWeight S b φ ε s T X ω) (referencePathLaw ν T x) ∧
        (Z : Ω → ℝ) ω = ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x) ∧
      (∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
        ((Z : Ω → ℝ) ω = (mollifiedPartition S b φ ε s T ν x ω).toReal : let _ := hω; Prop)) ∧
      Summable (fun n => ‖Q n‖) ∧
      HasSum Q Z ∧
      (∀ N : ℕ, ‖Z - ∑ n ∈ Finset.range (N + 1), Q n‖ ≤
        (∫ X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
          Real.exp |X ⟨T, T.2, le_rfl⟩| ∂referencePathLaw ν T x) *
            Real.sqrt (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
              (Nat.factorial (N + 1 + j) : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_mollifiedPartition_chronological_expansion_provider P S b I hI φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
