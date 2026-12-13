-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
import GreensCDRP.Polymer.Provider.P2PHolderMoment

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem p2pPolymer_lintegral_pathHolderSeminorm_le_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (T B η ε δ : ℝ), 1 < T → 1 < B →
      η ∈ Ioo 0 (1 / 2) → ε ∈ Ioo 0 1 → 0 < δ →
      ∃ K : ℝ, 0 < K ∧
        ∀ (β s y t x : ℝ) (h : s < t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
          β ∈ Icc (-B) B → δ ≤ t - s →
          ∀ Q : PathLaw s t,
            IsP2PPolymer (Z ω) β s y t x h Q →
              (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) ≤
              ENNReal.ofReal (K * (1 + |x| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16) +
                |y| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.p2pPolymer_lintegral_pathHolderSeminorm_le_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
