-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Limits.LogPairing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem coupledPartition_log_local_bound
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (s : ℝ) (ν : StandardWienerLaw) (Z : GreensCDRP.NormalizedGreenField Ω),
        GreensCDRP.IsNormalizedGreenField P S.W Z →
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ x ∈ K,
      (∀ᵐ ω ∂P,
        ω ∈ polymerDomain S b φ ε s T ν x ∧
        0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal|) P ∧
      Integrable (fun ω => |Real.log
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal|) P ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal -
          Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
            (lt_add_of_pos_right s hT)
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal|) P ∧
      (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal| ∂P) ≤ C ∧
      (∫ ω, |Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P) ≤ C ∧
      (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
        Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P) ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.coupledPartition_log_local_bound_provider φ T hT K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
