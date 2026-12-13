module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Chaos.Moment.EnvelopeScaling
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Negative moment envelopes

Uniform negative moments give finite envelopes and their temperature scaling identity in
`lem:mombd`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- The negative-order part of `lem:mombd` for the author's frozen extended envelope. -/
theorem normalized_chaos_negative_envelope :
    ∀ p : ℝ, p < 0 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ V : ℝ → ℝ → Lp ℝ 2 P,
      (∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
        (fun k z => rhoK k 0 0 r 0 z / heat r 0) (V β r)) →
      ∀ T β : ℝ, 0 ≤ T →
      let w : ℝ → ℝ≥0∞ := fun z =>
        if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
      let D : ℝ → ℝ → ℝ≥0∞ := fun H b =>
        ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), ∫⁻ ω, w (1 + V b r ω) ∂P
      1 ≤ D T β ∧ D T β < ∞ ∧ D T β = D (T * β ^ 4) 1 ∧
        ∀ r ∈ Set.Icc 0 T, (∀ᵐ ω ∂P, 0 < 1 + V β r ω) ∧
          Integrable (fun ω => (1 + V β r ω) ^ p) P := by
  intro p hp Ω _ P W hW I hI V hV T β hT w D
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  obtain ⟨C, -, hM2⟩ := normalized_chaos_uniform_negative_moment.{u} (-p) (max 1 |β|)
    (max 1 T) (by linarith) (by positivity) (by positivity)
  have hpt : ∀ r ∈ Set.Icc 0 T, (∀ᵐ ω ∂P, 0 < 1 + V β r ω) ∧
      (∫⁻ ω, ENNReal.ofReal (1 + V β r ω) ^ (-(-p)) ∂P) ≤ ENNReal.ofReal C ∧
      Integrable (fun ω => (1 + V β r ω) ^ (-(-p))) P := by
    intro r hr
    have hVr : HasChaosSeriesSum P I β
        (fun k q => rhoK k 0 0 r 0 q / heat (r - 0) (0 - 0)) (V β r) := by
      simpa only [sub_zero] using hV β r hr.1
    obtain ⟨h1, h2, h3, -⟩ := hM2 Ω P W hW I hI 0 0 r 0 β (V β r) hr.1
      (by rw [sub_zero]; exact hr.2.trans (le_max_right _ _)) (le_max_right _ _) hVr
    exact ⟨h1, h2, h3⟩
  have hw : ∀ z : ℝ, 0 < z → w z = ENNReal.ofReal z ^ p := by
    intro z hz
    simp only [w, hp.ne, hp, true_and, ite_false, not_le.mpr hz, abs_of_pos hz]
  have hle : D T β ≤ ENNReal.ofReal C := by
    refine iSup₂_le fun r hr => ?_
    obtain ⟨h1, h2, -⟩ := hpt r hr
    rw [neg_neg] at h2
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h2
    filter_upwards [h1] with ω hω
    exact hw _ hω
  have hzero : V β 0 = 0 := by
    have hd := hasChaosSeriesSum_normalized_diagonal P I 0 0 0 β
    simp only [sub_self] at hd
    exact hasChaosSeriesSum_unique P I β _ _ _ (hV β 0 le_rfl) hd
  have hone : (∫⁻ ω, w (1 + V β 0 ω) ∂P) = 1 := by
    have h0 : (fun ω => w (1 + V β 0 ω)) =ᵐ[P] fun _ => 1 := by
      have hc : (V β 0 : Ω → ℝ) =ᵐ[P] (0 : Lp ℝ 2 P) := by rw [hzero]
      filter_upwards [hc, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      rw [h1, h2, Pi.zero_apply, add_zero, hw 1 one_pos, ENNReal.ofReal_one, ENNReal.one_rpow]
    rw [lintegral_congr_ae h0, lintegral_one, measure_univ]
  refine ⟨?_, hle.trans_lt ENNReal.ofReal_lt_top,
    normalized_chaos_envelope_scale.{u} p Ω P W hW I hI V hV T β hT, fun r hr => ?_⟩
  · rw [← hone]
    exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 T) => ∫⁻ ω, w (1 + V β r ω) ∂P)
      (0 : ℝ) ⟨le_rfl, hT⟩ le_rfl
  · obtain ⟨h1, -, h3⟩ := hpt r hr
    rw [neg_neg] at h3
    exact ⟨h1, h3⟩

end GreensCDRP

end
