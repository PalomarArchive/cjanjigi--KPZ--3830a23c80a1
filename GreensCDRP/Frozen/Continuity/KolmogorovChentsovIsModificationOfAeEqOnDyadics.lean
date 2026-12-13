-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.Continuity.Provider.KolmogorovChentsovVersion

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u v

theorem kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics :
    ∀ m : ℕ, ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ X : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S, (∀ s, Measurable (X s)) →
    ∀ (A : ℝ) (α : Fin (m + 2) → ℝ) (ν : ℝ), 0 ≤ A → (∀ i, 0 < α i) → 0 < ν →
      (∀ r s : ↥(kolmogorovChentsovIndexSet m δ),
        ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i))) →
    ∀ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
      (∀ ω, Continuous fun s => Y s ω) →
      (∀ s, Measurable (Y s)) →
      (∀ s : ↥(kolmogorovChentsovIndexSet m δ), s.1 ∈ kolmogorovChentsovDyadicSet m δ → ∀ᵐ ω ∂μ, Y s ω = X s ω) →
      (∀ s, ∀ᵐ ω ∂μ, Y s ω = X s ω) ∧
      ((∀ᵐ ω ∂μ, Continuous fun s => X s ω) → ∀ᵐ ω ∂μ, ∀ s, Y s ω = X s ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
