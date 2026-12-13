module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Moment.PositiveEnvelope
import GreensCDRP.Chaos.Moment.EnvelopeScaling
import GreensCDRP.Chaos.Positivity.NegativeEnvelope
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Moments of the normalized chaos field

The positive-, zero-, and negative-order cases give finite moment envelopes and their
temperature scaling identity (`lem:mombd`).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP.Provider

universe u

/-- The positive-, zero-, and negative-order cases give finite moment envelopes and their
temperature scaling identity (`lem:mombd`). -/
theorem chaos_moment_bound :
    ∀ p : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → Lp ℝ 2 P,
        (∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
          (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V β r)) →
        ∀ (T β : ℝ), 0 ≤ T →
        let w : ℝ → ℝ≥0∞ := fun z =>
          if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
        let D : ℝ → ℝ → ℝ≥0∞ := fun H b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), ∫⁻ ω, w (1 + V b r ω) ∂P
        D T β < ∞ ∧ D T β = D (T * β ^ 4) 1 ∧
          (0 < p → D T β ≤ ENNReal.ofReal (C * Real.exp (C * β ^ 4 * T))) :=
by
  intro p
  by_cases hp : 0 < p
  · obtain ⟨C, hC, hbound⟩ := normalized_chaos_positive_envelope.{u} p hp
    refine ⟨C, hC, ?_⟩
    intro Ω m P W hW I hI V hV T β hT
    have hb := hbound Ω P W hW I hI V hV T β hT
    exact ⟨hb.2.1, normalized_chaos_envelope_scale p Ω P W hW I hI V hV T β hT,
      fun _ => hb.2.2⟩
  · by_cases hz : p = 0
    · subst p
      refine ⟨1, zero_lt_one, ?_⟩
      intro Ω m P W hW I hI V hV T β hT
      have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
      have hs (H : ℝ) (hH : 0 ≤ H) :
          (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), (1 : ℝ≥0∞)) = 1 := by
        apply le_antisymm
        · exact iSup_le fun _ => iSup_le fun _ => le_rfl
        · exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, hH⟩ le_rfl
      dsimp only
      simp only [ite_true, lintegral_one, measure_univ, lt_self_iff_false,
        false_implies, and_true]
      rw [hs T hT, hs (T * β ^ 4) (mul_nonneg hT (by positivity))]
      exact ⟨by simp, rfl⟩
    · have hn : p < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      refine ⟨1, zero_lt_one, ?_⟩
      intro Ω m P W hW I hI V hV T β hT
      have hb := normalized_chaos_negative_envelope p hn Ω P W hW I hI V hV T β hT
      exact ⟨hb.2.1, hb.2.2.1, fun h => (hp h).elim⟩

end GreensCDRP.Provider

end
