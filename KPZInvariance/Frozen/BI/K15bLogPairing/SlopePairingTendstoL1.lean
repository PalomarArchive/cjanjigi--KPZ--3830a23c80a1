-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Limits.LogPairing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem slopePairing_tendsto_L1
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (Uε : {a : ℝ // 0 < a} → Ω → PositiveProfile) (U : Ω → PositiveProfile)
    (hUε : ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      IsMollifiedPartitionVersion P S b φ ε s T ν (Uε ε))
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s (s + T)
        (lt_add_of_pos_right s hT) (U ω).1)
    (f : SpatialTestFunction) :
    (∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Uε ε ω).1 x))) ∧
      Integrable (fun ω => slopePairing f (Uε ε ω)) P ∧
      Integrable (fun q : ℝ × Ω => deriv f.1 q.1 *
        Real.log ((Uε ε q.2).1 q.1)) ((volume : Measure ℝ).prod P) ∧
      Integrable (fun q : ℝ × Ω => |deriv f.1 q.1| *
        |Real.log ((Uε ε q.2).1 q.1) - Real.log ((U q.2).1 q.1)|)
          ((volume : Measure ℝ).prod P) ∧
      Integrable (fun ω => |slopePairing f (Uε ε ω) - slopePairing f (U ω)|) P) ∧
    (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((U ω).1 x))) ∧
    Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((U q.2).1 q.1))
      ((volume : Measure ℝ).prod P) ∧
    Integrable (fun ω => slopePairing f (U ω)) P ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ ω, |slopePairing f (Uε ε ω) - slopePairing f (U ω)| ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.slopePairing_tendsto_L1_provider P S b φ s T hT ν Z hZ Uε U hUε hU f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
