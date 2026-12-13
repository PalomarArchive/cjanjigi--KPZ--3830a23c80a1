module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Moment.Temperature

/-!
# Temperature increment moments

Temperature increments of the normalized chaos field satisfy the estimate of `lem:betamoment`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP.Provider

universe u

/-- Temperature increments of the normalized chaos field satisfy the estimate of
`lem:betamoment`. Source: `lem:betamoment`. -/
theorem chaos_inverse_temperature_increment_moment_le :
    ∀ p : ℝ, 4 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ (β₁ β₂ : ℝ) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P),
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₁
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z)) →
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₂
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z)) →
        ∀ t x : ℝ, 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal |V₁ t x ω - V₂ t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * t ^ (p / 4) * |β₁ - β₂| ^ p *
            Real.exp (C * |β₁| ^ p * t ^ (p / 4))) *
            (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
              ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V₂ r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V₂ r 0 ω| ^ p) ∂P) :=
by
  exact GreensCDRP.normalized_chaos_temperature_increment_moment_le

end GreensCDRP.Provider

end
