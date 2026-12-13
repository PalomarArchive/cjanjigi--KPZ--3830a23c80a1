-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.GreenIdentification

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_greenSuperposition_chronological_expansion
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ (A : ℕ → ℝ × Ω → ℝ) (U : ℕ → ℝ → Lp ℝ 2 P)
      (K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
      (Q : ℕ → Lp ℝ 2 P) (V : Lp ℝ 2 P),
      (∀ n, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (fun ω h => S.W h ω) inferInstance)] (A n)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (fun ω => A n (y, ω)) =ᵐ[P] (I n (greenChaosKernel n s T x y) : Ω → ℝ)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (U n y : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        ‖U n y‖ = Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) ∧
      (∀ n, Integrable (U n) (volume : Measure ℝ)) ∧
      (∀ n, Q n = ∫ y, U n y) ∧
      (∀ n, Integrable (fun p : ℝ × Ω =>
        initialProfile (S.B p.2) 0 p.1 * A n p) (volume.prod P)) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun y => initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
        (Q n : Ω → ℝ) ω = ∫ y, initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun y => initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y) ∧
        (K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω =
          ∫ y, initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z *
          initialProfile (S.B ω) 0 y),
          K n ω z = initialChaosKernel n s T x (initialProfile (S.B ω) 0)
            (fun i => (z i).1) (fun i => (z i).2) hb) ∧
      (∀ n, ∃ hK : K n ∈ initialChronologicalKernelSpace P S.B n,
        ∀ J, IsInitialChaosAction P S.B I J → Q n = J n ⟨K n, hK⟩) ∧
      (∀ n, ‖Q n‖ ^ 2 = ‖K n‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (Q n) (Q j) = 0) ∧
      (∀ᵐ ω ∂P,
        ∃ hb : Integrable (fun y => GreensCDRP.heat T (x - y) *
          initialProfile (S.B ω) 0 y),
          (Q 0 : Ω → ℝ) ω = initialHeatAverage T (initialProfile (S.B ω) 0) x hb) ∧
      Summable (fun n => ‖Q n‖) ∧
      HasSum Q V ∧
      (∀ᵐ ω ∂P,
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y) ∧
        (V : Ω → ℝ) ω = ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y) ∧
      (∀ᵐ ω ∂P, 0 < (V : Ω → ℝ) ω ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s T.property)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ≠ ∞ ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s T.property)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) =
            ENNReal.ofReal ((V : Ω → ℝ) ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_greenSuperposition_chronological_expansion_provider P S Z hZ I hI s T x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
