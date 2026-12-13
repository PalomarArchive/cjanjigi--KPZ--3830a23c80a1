module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UniformSpace.Cauchy
import GreensCDRP.Continuity.KCAssembly
import GreensCDRP.Continuity.KCIsoBound
import GreensCDRP.Continuity.KCDegenerate
import Mathlib.Tactic

/-!
# Isotropic Kolmogorov–Chentsov theorem on the paper carrier

For `thm:KC(a)`, small moments force almost-sure constancy. Otherwise the corrected
parent-chain bound gives the explicit seminorm constant, and one positive order constructs
a continuous extension serving every admissible order. This documents the current route;
the interpretation of E7 concerning the commented source proof remains unresolved.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u v

/-- Construct one measurable continuous extension with all the explicit isotropic seminorm
moment estimates of `thm:KC(a)` and `kolm-c-4`. -/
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
  by
  intro m δ hδ S _ _ _ _ _ Ω _ μ _ X hX A α ν hA hα hν hmom
  -- Below the increment exponent, subdivision forces dyadic values to agree almost surely.
  by_cases hdeg : ν < ((m + 2 : ℕ) : ℝ) + α
  · have hd : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) + α := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hae := kc_ae_eq_of_degenerate X hX hν (fun _ => ((m + 2 : ℕ) : ℝ) + α)
      (fun _ => hd) (fun _ => hdeg) hmom
    obtain ⟨Y, hc, hm, hag, hconst⟩ := kc_exists_modification_of_ae_eq hδ X hX hae
    refine ⟨Y, hc, hm, hag, fun σ _ => ?_⟩
    have h0 : ∀ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (Y s ω) (Y r ω) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) = 0 :=
      fun ω => kc_iSup_ratio_eq_zero_of_const (fun s => Y s ω) (hconst ω) hν σ
    simp only [h0, lintegral_zero, zero_le]
  · -- In the remaining regime, extend at order `α/(2ν)` and transfer every admissible bound.
    have hdeg' : ((m + 2 : ℕ) : ℝ) + α ≤ ν := not_lt.mp hdeg
    exact kc_exists_modification_of_dyadic_bound hδ X hX hν
      (fun σ => ∀ i, σ i ∈ Set.Ioo 0 (α / ν)) (fun σ hσ i => (hσ i).1) (α / (2 * ν))
      (fun _ => ⟨by positivity, by
        rw [div_lt_div_iff_of_pos_left hα (by positivity) hν]; linarith⟩)
      (fun σ => ENNReal.ofReal (A * (∑ i, (2 : ℝ) ^ (σ i + 1) /
        ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - (2 : ℝ) ^ (-(α / ν))))) ^ ν))
      ENNReal.ofReal_ne_top
      (fun σ hσ => kc_iso_dyadic_bound hδ X hX hA hα hdeg' hmom σ hσ)

end GreensCDRP.Provider

end
