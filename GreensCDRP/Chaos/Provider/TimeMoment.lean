module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Moment.Time

/-!
# Time increment moments

Time increments of the normalized chaos field satisfy the estimate of `lem:thmoment`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP.Provider

universe u

/-- Time increments of the normalized chaos field satisfy the estimate of `lem:thmoment`.
Source: `lem:thmoment`. -/
theorem chaos_time_increment_moment_le_min_gap_lt_one :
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
        ∀ T K : ℝ, 1 ≤ T → 1 ≤ K → ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ t x : ℝ,
        t ∈ Set.Icc 0 T → t + h ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
        let D := ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T),
          ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V r 0 ω| ^ p) ∂P
        ((∫⁻ ω, ENNReal.ofReal |V (t + h) x ω - V t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * |β| ^ p * T ^ (3 * p / 4) * K ^ p * h ^ (p / 14)) * D) ∧
        (∀ δ ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
          (∫⁻ ω, ENNReal.ofReal |V (t + h) x ω - V t x ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * δ ^ (-3 * p / 2) * T ^ (3 * p / 4) *
              K ^ p * h ^ (p / 4)) * D) :=
  by exact GreensCDRP.normalized_chaos_time_increment_moment_le

end GreensCDRP.Provider

end
