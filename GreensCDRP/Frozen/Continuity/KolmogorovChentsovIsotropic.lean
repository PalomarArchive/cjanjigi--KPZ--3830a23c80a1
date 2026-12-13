-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.Continuity.Provider.KolmogorovChentsovIsotropic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u v

theorem kolmogorov_chentsov_isotropic :
    ∀ m : ℕ, ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S, (∀ r, Measurable (X r)) →
    ∀ A α ν : ℝ, 0 ≤ A → 0 < α → 0 < ν →
      (∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
        ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α))) →
      ∃ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
        (∀ ω, Continuous fun s => Y s ω) ∧
        (∀ s, Measurable (Y s)) ∧
        (∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ,
          ∀ᵐ ω ∂μ, Y s ω = X ⟨s.1, hs⟩ ω) ∧
        ∀ σ : Fin (m + 2) → ℝ, (∀ i, σ i ∈ Set.Ioo 0 (α / ν)) →
          ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
              ENNReal.ofReal
                (|dist (Y s ω) (Y r ω) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) ∂μ ≤
            ENNReal.ofReal (A * (∑ i, (2 : ℝ) ^ (σ i + 1) /
              ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - (2 : ℝ) ^ (-(α / ν))))) ^ ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kolmogorov_chentsov_isotropic
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
