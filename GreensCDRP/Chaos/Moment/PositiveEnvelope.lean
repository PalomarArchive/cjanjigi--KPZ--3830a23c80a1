module

public import GreensCDRP.WalshChaos.ChaosSumMoment
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Positive moments of the normalized chaos field

The positive-order envelope of `lem:mombd` is finite and satisfies `eq:momexp`.
Apply the uniform pointwise chaos bound and take the supremum over the time interval;
the diagonal convention supplies the lower bound one.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The positive-order envelope in `lem:mombd` lies between one and the exponential
bound `eq:momexp`, uniformly in the probability space, noise, and integral family. -/
theorem normalized_chaos_positive_envelope :
    ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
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
        1 ≤ D T β ∧ D T β < ∞ ∧
          D T β ≤ ENNReal.ofReal (C * Real.exp (C * β ^ 4 * T)) :=
by
  intro p hp
  -- Choose the pointwise constant before the probability space and the family.
  obtain ⟨C, hC, hpoint⟩ := exists_chaos_sum_abs_moment_bound_uniform.{u} p hp
  refine ⟨C, hC, ?_⟩
  intro Ω m P W hW I hI V hV T β hT
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let D : ℝ≥0∞ :=
    ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T), ∫⁻ ω,
      (if p = 0 then 1 else if p < 0 ∧ 1 + V β r ω ≤ 0 then ∞
        else ENNReal.ofReal |1 + V β r ω| ^ p) ∂P
  change 1 ≤ D ∧ D < ∞ ∧
    D ≤ ENNReal.ofReal (C * Real.exp (C * β ^ 4 * T))
  -- Take the supremum of the pointwise bounds over the time interval.
  have hupper : D ≤ ENNReal.ofReal (C * Real.exp (C * β ^ 4 * T)) := by
    refine iSup₂_le fun r hr => ?_
    have hvr := hV β r hr.1
    have hb := hpoint Ω P W hW I hI 0 0 r 0 β (V β r) hr.1
      (by simpa only [sub_zero] using hvr)
    simp only [sub_zero] at hb
    simp only [hp.ne', not_lt_of_ge hp.le, false_and, ↓reduceIte]
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hC.le (by positivity)))
  refine ⟨?_, hupper.trans_lt ENNReal.ofReal_lt_top, hupper⟩
  -- At time zero the normalized chaos sum is one.
  have hvzero : V β 0 = 0 :=
    hasChaosSeriesSum_unique P I β _ (V β 0) 0 (hV β 0 le_rfl)
      (by simpa only [sub_self] using
        hasChaosSeriesSum_normalized_diagonal P I 0 0 0 β)
  have hzero :
      (∫⁻ ω,
        (if p = 0 then 1 else if p < 0 ∧ 1 + V β 0 ω ≤ 0 then ∞
          else ENNReal.ofReal |1 + V β 0 ω| ^ p) ∂P) = 1 := by
    rw [hvzero]
    have heq : (fun ω =>
        (if p = 0 then (1 : ℝ≥0∞) else
          if p < 0 ∧ 1 + (0 : Lp ℝ 2 P) ω ≤ 0 then ∞
          else ENNReal.ofReal |1 + (0 : Lp ℝ 2 P) ω| ^ p)) =ᵐ[P] fun _ => 1 := by
      filter_upwards with ω
      simp
    rw [lintegral_congr_ae heq, lintegral_one, measure_univ]
  calc
    1 = _ := hzero.symm
    _ ≤ D := le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, hT⟩ le_rfl

end GreensCDRP

end
