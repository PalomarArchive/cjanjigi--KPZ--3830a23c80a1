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
import GreensCDRP.Polymer.Provider.M2MTotalVariation

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem m2mPolymer_totalVariation_div_two_le_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ)
      (h₁ : (μ₁, ζ₁) ∈ icmm 4) (h₂ : (μ₂, ζ₂) ∈ icmm 4) (M₁ M₂ : PathLaw s t),
      (∃ Q, IsM2MPolymer (Z ω) β s t h μ₁ ζ₁ Q M₁) → (∃ Q, IsM2MPolymer (Z ω) β s t h μ₂ ζ₂ Q M₂) →
      letI : IsFiniteMeasureOnCompacts μ₁ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.1)
      letI : IsFiniteMeasureOnCompacts ζ₁ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.2.1)
      letI : IsFiniteMeasureOnCompacts μ₂ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.1)
      letI : IsFiniteMeasureOnCompacts ζ₂ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.2.1)
      let a₁₁ := measureToMeasurePartitionFunction (Z ω) β s t h μ₁ ζ₁
      let a₁₂ := measureToMeasurePartitionFunction (Z ω) β s t h μ₁ ζ₂
      let a₂₂ := measureToMeasurePartitionFunction (Z ω) β s t h μ₂ ζ₂
      0 < a₁₂ ∧ (M₁.toMeasure.toSignedMeasure - M₂.toMeasure.toSignedMeasure).totalVariation univ / 2 ≤
        (if a₁₂ = ∞ then ∞ else
          measureToMeasurePartitionFunction (Z ω) β s t h μ₁ (formalTV ζ₂ ζ₁) / a₁₁ +
          a₁₂ * ((a₁₁⁻¹ - a₁₂⁻¹) + (a₁₂⁻¹ - a₁₁⁻¹)) +
          measureToMeasurePartitionFunction (Z ω) β s t h (formalTV μ₂ μ₁) ζ₂ / a₁₂ +
          a₂₂ * ((a₁₂⁻¹ - a₂₂⁻¹) + (a₂₂⁻¹ - a₁₂⁻¹))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.m2mPolymer_totalVariation_div_two_le_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
