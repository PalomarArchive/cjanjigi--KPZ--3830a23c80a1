-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem mollifiedPartition_bridge_disintegration
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (x : ℝ) :
    ∀ᵐ ω ∂P,
      ω ∈ polymerDomain S b φ ε s T ν x ∧
      Integrable (fun X => pathWeight S b φ ε s T X ω)
        (referencePathLaw ν T x) ∧
      (∀ᵐ y ∂(volume : Measure ℝ),
        0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
        bridgePartition b S.W φ ε s T hT ν x y ω < ⊤ ∧
        Integrable (fun X => pathWickWeight b S.W φ ε s T X ω)
          (PathLaws.brownianBridgeLaw hT x y ν.1 :
            Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y)) (volume : Measure ℝ) ∧
      mollifiedPartition S b φ ε s T ν x ω =
        ∫⁻ y, ENNReal.ofReal (GreensCDRP.heat T (y - x)) *
          bridgePartition b S.W φ ε s T hT ν x y ω *
            ENNReal.ofReal (Real.exp (mollifiedHeight φ ε (S.B ω) y)) ∧
      (mollifiedPartition S b φ ε s T ν x ω).toReal =
        ∫ y, GreensCDRP.heat T (y - x) *
          (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
            Real.exp (mollifiedHeight φ ε (S.B ω) y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedPartition_bridge_disintegration_provider P S b φ ε hε s T hT ν x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
