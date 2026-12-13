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
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
import GreensCDRP.Polymer.Provider.M2MFiniteDimMarginal

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem m2mPolymer_finiteDimLaw_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
      (hPair : (μ, ζ) ∈ icmm 4) (M : PathLaw s t),
      (∃ Q, IsM2MPolymer (Z ω) β s t h μ ζ Q M) →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
        (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hdenPos hdenFinite hpartitionField hstep,
          M.toMeasure.map (fun X i => X (τ i)) =
            m2mFiniteDimLaw (Z ω) β s t h μ ζ hPair τ hτ hs ht
              hdenPos hdenFinite hpartitionField hstep :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
