-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Convergence.Provider.PartitionConvergence

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

theorem measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t)
        (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n < tn n)
        (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ),
        Tendsto βn atTop (𝓝 β) → Tendsto sn atTop (𝓝 s) →
        Tendsto tn atTop (𝓝 t) → (∀ n, (μn n, ζn n) ∈ icmm 4) →
        (∃ a : ℝ, a < 1 / (2 * (t - s)) ∧
          (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
              Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞) →
        TendstoVaguely ζn ζ → TendstoVaguely μn μ →
        (∀ n, measureToMeasurePartitionFunction (Z ω) (βn n) (sn n) (tn n) (hn n)
          (μn n) (ζn n) < ∞) ∧
        measureToMeasurePartitionFunction (Z ω) β s t h μ ζ < ∞ ∧
        Tendsto (fun n => (measureToMeasurePartitionFunction (Z ω) (βn n) (sn n) (tn n) (hn n)
          (μn n) (ζn n)).toReal) atTop
          (𝓝 (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ).toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
