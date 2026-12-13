-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.Continuity.Provider.KolmogorovChentsovAnisotropic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u v

theorem kolmogorov_chentsov_anisotropic :
    ∀ m : ℕ, ∀ α : Fin (m + 2) → ℝ, ∀ ν : ℝ, (∀ i, 0 < α i) → 0 < ν →
    ∃ C : (Fin (m + 2) → ℝ) → ℝ,
    ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S, (∀ r, Measurable (X r)) →
    ∀ A : ℝ, 0 ≤ A →
      (∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
        ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i))) →
      ∃ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
        (∀ ω, Continuous fun s => Y s ω) ∧
        (∀ s, Measurable (Y s)) ∧
        (∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ,
          ∀ᵐ ω ∂μ, Y s ω = X ⟨s.1, hs⟩ ω) ∧
        ∀ σ : Fin (m + 2) → ℝ,
          (∀ i, σ i ∈ Set.Ioo 0 ((((m + 2 : ℕ) : ℝ) + α i) *
            (1 - ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹) / ν)) →
          ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
              ENNReal.ofReal
                (|dist (Y s ω) (Y r ω) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) ∂μ ≤
            ENNReal.ofReal (A * C σ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kolmogorov_chentsov_anisotropic
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
