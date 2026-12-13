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
import GreensCDRP.Polymer.Provider.M2MWeakConvergence

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem m2mPolymer_tendsto_of_tendstoVaguely_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t) (p : ℝ≥0), 24 < p →
      ∀ (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ) (βn : ℕ → ℝ),
      (∀ n : ℕ, (μn n, ζn n) ∈ icmm p) → (μ, ζ) ∈ icmm p →
      (∃ a : ℝ, a ≤ 1 / (2 * (t - s)) ∧
        (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
            Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞) →
      TendstoVaguely μn μ → TendstoVaguely ζn ζ → Tendsto βn atTop (𝓝 β) →
      ∀ (Mn : ℕ → PathLaw s t) (M : PathLaw s t),
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) (βn n) s t h (μn n) (ζn n) Q (Mn n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ ζ Q M) →
        Tendsto Mn atTop (𝓝 M) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.m2mPolymer_tendsto_of_tendstoVaguely_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
