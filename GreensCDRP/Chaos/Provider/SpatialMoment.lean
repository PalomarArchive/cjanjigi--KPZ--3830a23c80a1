module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Moment.Spatial

/-!
# Spatial increment moments

Spatial increments of the normalized chaos field satisfy the estimate of `lem:xymoment`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP.Provider

universe u

/-- Spatial increments of the normalized chaos field satisfy the estimate of `lem:xymoment`.
Source: `lem:xymoment`. -/
theorem chaos_spatial_increment_moment_le :
    ∀ p : ℝ, 2 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ (β : ℝ) (V : ℝ → ℝ → Lp ℝ 2 P),
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
          (fun k q => rhoK k 0 0 r z q / heat r z) (V r z)) →
        ∀ t x y : ℝ, 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal |V t y ω - V t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * |β| ^ p * |x - y| ^ (p / 2)) *
            (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
              ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V r 0 ω| ^ p) ∂P) :=
by
  exact GreensCDRP.normalized_chaos_spatial_increment_moment_le

end GreensCDRP.Provider

end
