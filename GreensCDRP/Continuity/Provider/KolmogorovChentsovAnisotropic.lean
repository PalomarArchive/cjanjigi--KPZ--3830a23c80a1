module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.Continuity.KCAssembly
import GreensCDRP.Continuity.KCAnisoBound
import GreensCDRP.Continuity.KCAnisoLevels

/-!
# Corrected anisotropic Kolmogorov–Chentsov theorem

The E7 correction to `thm:KC(a)` uses orders below
`τ i * (1 - ∑ j, (τ j)⁻¹) / ν`, with `τ i = m+2+α i`. Choose the moment coefficient
before the gap and process, then use one positive constant order to construct the same
continuous extension for every admissible order.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u v

/-- Construct a continuous extension with all corrected anisotropic seminorm bounds, using
a coefficient function uniform in `δ` and chosen before the process (`thm:KC(a)`, E7). -/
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
  by
  intro m α ν hα hν
  -- The dyadic coefficient is independent of the gap, target space, measure, and process.
  obtain ⟨C, hC⟩ := kc_aniso_dyadic_bound m α ν hα hν
  refine ⟨C, ?_⟩
  intro δ hδ S _ _ _ _ _ Ω _ μ _ X hX A hA hmom
  -- A single admissible positive order constructs `Y`; density transfers all the other bounds.
  obtain ⟨c₀, hc₀, hc₀lt⟩ := kc_aniso_exists_admissible hα hν
  exact kc_exists_modification_of_dyadic_bound hδ X hX hν
    (fun σ => ∀ i, σ i ∈ Set.Ioo 0 ((((m + 2 : ℕ) : ℝ) + α i) *
      (1 - ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹) / ν))
    (fun σ hσ i => (hσ i).1) c₀ (fun i => ⟨hc₀, hc₀lt i⟩) (fun σ => ENNReal.ofReal (A * C σ))
    ENNReal.ofReal_ne_top (fun σ hσ => hC δ hδ S Ω μ X hX A hA hmom σ hσ)

end GreensCDRP.Provider

end
