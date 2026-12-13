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
import GreensCDRP.Polymer.Provider.M2MTotalVariationVagueConvergence

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem m2mPolymer_totalVariation_tendsto_of_formalTV_tendstoVaguely_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t) (μn ζn : ℕ → ↥icm) (μ ζ : ↥icm),
      (∃ a : ℝ, a < 1 / (2 * (t - s)) ∧
        (⨆ n : ℕ, ∫⁻ x : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2))) ∂(ζn n).1) < ∞ ∧
        (⨆ n : ℕ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(a * y ^ 2))) ∂(μn n).1) < ∞) →
      letI : IsFiniteMeasureOnCompacts μ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
      letI : IsFiniteMeasureOnCompacts ζ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl ζ.2)
      TendstoVaguely (fun n =>
        letI : IsFiniteMeasureOnCompacts (μn n).1 :=
          isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
        formalTV (μn n).1 μ.1) 0 →
      TendstoVaguely (fun n =>
        letI : IsFiniteMeasureOnCompacts (ζn n).1 :=
          isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (ζn n).2)
        formalTV (ζn n).1 ζ.1) 0 →
      ∀ (x y : ℝ) (backward_n forward_n : ℕ → PathLaw s t)
        (backward forward : PathLaw s t),
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (μn n).1 (Measure.dirac x) Q (backward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x) Q backward) →
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) (ζn n).1 Q (forward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) ζ.1 Q forward) →
        Tendsto (fun n =>
          let difference := (backward_n n).toMeasure.toSignedMeasure - backward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          let difference := (forward_n n).toMeasure.toSignedMeasure - forward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.m2mPolymer_totalVariation_tendsto_of_formalTV_tendstoVaguely_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
