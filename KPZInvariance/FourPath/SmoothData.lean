module

public import KPZInvariance.FourPath.TerminalReward
public import PathLaws.Brownian.FeynmanKacRegularity.Basic

@[expose] public section

/-! # Smooth four-path Feynman–Kac data, [BI-4.4]–[BI-4.6] -/

open MeasureTheory
open scoped NNReal

namespace KPZInvariance

/-- K9A's literal coefficients supply smooth Feynman–Kac data with the
prescribed growth intercept and rate, as required in [BI-4.6]. -/
theorem exists_fourPath_smooth_data (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) :
    ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
      (∀ y, D.potential y = fourPathPotential φ ε y) ∧
      (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
      D.growthIntercept = 0 ∧ D.growthRate = 2 := by
  -- The common fixed-scale derivative bound comes directly from K9A.
  obtain ⟨K, hK⟩ := fourPath_fixed_scale_bounds_provider φ ε hε
  have hV := fourPathPotential_smooth_provider φ ε hε
  have hG := fourPathTerminalLog_smooth_provider φ ε hε
  let D : PathLaws.SmoothFeynmanKacData (Fin 4) := {
    potential := ⟨fourPathPotential φ ε, hV.continuous⟩
    terminalLog := ⟨fourPathTerminalLog φ ε, hG.continuous⟩
    potential_smooth := hV.of_le (by norm_num)
    terminalLog_smooth := hG.of_le (by norm_num)
    growthIntercept := 0
    growthRate := 2
    terminalLog_growth := fun y => by
      have hg := fourPathTerminalLog_growth_provider φ ε hε y
      change |fourPathTerminalLog φ ε y| ≤ 0 + 2 * ∑ i : Fin 4, |y i|
      rw [abs_of_nonneg hg.1, zero_add]
      exact hg.2
    derivativeBound := K
    potential_bound := fun y => (hK y).1
    potential_fderiv_bound := fun y => (hK y).2.1
    potential_second_bound := fun y => (hK y).2.2.1
    terminalLog_fderiv_bound := fun y => (hK y).2.2.2.1
    terminalLog_second_bound := fun y => (hK y).2.2.2.2 }
  exact ⟨D, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

end KPZInvariance
