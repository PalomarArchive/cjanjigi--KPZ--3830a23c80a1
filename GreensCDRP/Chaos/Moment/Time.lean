module

public import GreensCDRP.Chaos.Moment.TimeGapV2

/-!
# CDRP time moments

The v1 estimate of arXiv:2208.11255v3, lem:thmoment, obtained by restricting the
restored unit-gap estimate to 0 < δ < 1. Its approved statement is unchanged.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP

universe u

/-- The CDRP time-increment estimates of lem:thmoment with the temperature-dependent
moment envelope (E12), restricted to gaps 0 < δ < 1. -/
theorem normalized_chaos_time_increment_moment_le :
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
              K ^ p * h ^ (p / 4)) * D) := by
  intro p hp
  obtain ⟨C, hC, hbound⟩ := Chaos.chaos_time_increment_moment_le_gap_le_one.{u} p hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW I hI β V hV T K hT hK h hh t x ht hth hx
  obtain ⟨hfirst, hgap⟩ := hbound Ω P W hW I hI β V hV T K hT hK h hh t x ht hth hx
  exact ⟨hfirst, fun δ hδ => hgap δ ⟨hδ.1, hδ.2.le⟩⟩

end GreensCDRP

end
