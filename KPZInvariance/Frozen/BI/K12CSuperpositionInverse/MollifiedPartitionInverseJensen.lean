-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem mollifiedPartition_inverse_jensen
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun a : ℝ × Ω => GreensCDRP.heat T (a.1 - x) *
      ((bridgePartition b S.W φ ε s T hT ν x a.1 a.2).toReal *
        Real.exp (mollifiedHeight φ ε (S.B a.2) a.1)) ^ (-p))
      ((volume : Measure ℝ).prod P) ∧
    ∀ᵐ ω ∂P,
      ω ∈ polymerDomain S b φ ε s T ν x ∧
      (∀ᵐ y ∂(volume : Measure ℝ),
        0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
        bridgePartition b S.W φ ε s T hT ν x y ω < ⊤) ∧
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p))
        (volume : Measure ℝ) ∧
      (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p) ≤
        ∫ y, GreensCDRP.heat T (y - x) *
          ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
            Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedPartition_inverse_jensen_provider P S b φ ε hε s T hT ν p hp x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
