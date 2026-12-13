-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.External.Provider.KolmogorovChentsovMetric

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

theorem kolmogorov_chentsov_metric :
    ∀ C₀ Q ν q : ℝ, 0 < C₀ → 0 < Q → 0 < ν → Q < q →
    ∃ L : ℝ → ℝ → ℝ,
    ∀ (Θ : Type u) [MetricSpace Θ], TotallyBounded (Set.univ : Set Θ) →
      (∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set Θ) →
        (Metric.coveringNumber η (Set.univ : Set Θ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q))) →
    ∀ (S : Type v) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : Θ → Ω → S, (∀ u, Measurable (X u)) →
    ∀ A : ℝ, 0 < A →
      (∀ u v : Θ,
        ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * dist u v ^ q)) →
      ∃ Y : Θ → Ω → S,
        (∀ u, Measurable (Y u)) ∧
        (∀ u, ∀ᵐ ω ∂μ, Y u ω = X u ω) ∧
        (∀ ω, ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν), ∃ K : ℝ, ∀ u v : Θ,
          dist (Y u ω) (Y v ω) ≤ K * dist u v ^ θ) ∧
        ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν),
          ∫⁻ ω, (⨆ (u : Θ) (v : Θ) (_ : u ≠ v),
              ENNReal.ofReal (dist (Y u ω) (Y v ω) ^ ν / dist u v ^ (θ * ν))) ∂μ ≤
            ENNReal.ofReal (A * L θ (Metric.diam (Set.univ : Set Θ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kolmogorov_chentsov_metric
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
