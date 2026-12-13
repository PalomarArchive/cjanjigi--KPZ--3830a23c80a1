-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Limits.CoupledPartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem mollifiedPartition_tendsto_greenSuperposition_L2
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (x : ℝ) :
    (∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
      MemLp (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal) 2 P ∧
      Integrable (fun ω => ((mollifiedPartition S b φ ε s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2) P) ∧
    (∀ᵐ ω ∂P,
      0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
      GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
    MemLp (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
      (lt_add_of_pos_right s hT)
      (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) 2 P ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ ω, ((mollifiedPartition S b φ ε s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2 ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedPartition_tendsto_greenSuperposition_L2_provider P S b φ s T hT ν Z hZ x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
