-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Provider.EndpointMoment

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

theorem chaos_endpoint_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
      ∃ C' : ℝ, 0 < C' ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
        (∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
          (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x)) →
        ∀ s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ, s₁ ≤ t₁ → s₂ ≤ t₂ →
        let T := max 1 (max |t₁ - t₂| (max (t₁ - s₁) (t₂ - s₂)))
        let K := max 1 (max |x₁ - x₂| (max |y₁ - y₂|
          (max |x₁ - y₁| (max |x₁ - y₂| (max |x₂ - y₁| |x₂ - y₂|)))))
        let X : ℝ → ℝ → ℝ → ℝ → ℝ → Ω → ℝ := fun b s y t x ω =>
          1 + V b s y t x ω
        let w : ℝ → ℝ → ℝ≥0∞ := fun q z =>
          if q = 0 then 1 else if q < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ q
        let D : ℝ → ℝ → ℝ≥0∞ := fun q b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T), ∫⁻ ω, w q (X b 0 0 r 0 ω) ∂P
        let A₁₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
          |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14)
        let A₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
          |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4)
        (∀ B : ℝ, 0 < B → ∀ β ∈ Set.Icc (-B) B,
          (∫⁻ ω, ENNReal.ofReal |X β s₁ y₁ t₁ x₁ ω - X β s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * B ^ p * T ^ (2 * p) * K ^ p * A₁₄) * D p B) ∧
        (∀ B : ℝ, 1 ≤ B → ∀ β₁ ∈ Set.Icc (-B) B, ∀ β₂ ∈ Set.Icc (-B) B,
          ((∫⁻ ω, ENNReal.ofReal
              |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ p *
              (A₁₄ + |β₁ - β₂| ^ p)) * D p B) ∧
          ((∫⁻ ω, ENNReal.ofReal
              |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P) ≤
            ENNReal.ofReal (C' * Real.exp
              (C' * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p *
              (A₁₄ + |β₁ - β₂| ^ p)) *
                D (-2 * p / θ₂) B ^ (2 * θ₂) * D (p / θ₁) B ^ θ₁) ∧
          (∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ < t₁ - s₁ → δ < t₂ - s₂ →
            ((∫⁻ ω, ENNReal.ofReal
                |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
              ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) *
                δ ^ (-3 * p / 2) * K ^ p * (A₄ + |β₁ - β₂| ^ p)) * D p B) ∧
            ((∫⁻ ω, ENNReal.ofReal
                |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P) ≤
              ENNReal.ofReal (C' * Real.exp
                (C' * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) *
                  δ ^ (-3 * p / 2) * K ^ p * (A₄ + |β₁ - β₂| ^ p)) *
                    D (-2 * p / θ₂) B ^ (2 * θ₂) * D (p / θ₁) B ^ θ₁))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.chaos_endpoint_increment_moment_le
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

