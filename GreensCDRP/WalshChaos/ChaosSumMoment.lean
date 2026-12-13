module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.WalshChaos.ChaosMoment
import GreensCDRP.WalshChaos.RhoKNorm
import GreensCDRP.Analysis.RhoKCoefficient
import GreensCDRP.Analysis.RhoKCoefficientGrowth
import GreensCDRP.MeasureTheory.MomentNorm
import GreensCDRP.WalshChaos.RhoKDiagonal
import GreensCDRP.WalshChaos.ChaosSumConventions
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Positive moments of the normalized chaos sum

The positive-order bound `eq:momexp` in `lem:mombd` follows from the multiple-integral
moment estimate, the normalized kernel norms, and their coefficient-series bound.
The constant is chosen before the probability space, white noise, and integral family.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

private lemma quarter_sq (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    ((u ^ (1 / 4 : ℝ)) ^ k) ^ 2 = u ^ ((k : ℝ) / 2) := by
  rw [← pow_mul, ← Real.rpow_mul_natCast hu]
  congr 1
  push_cast
  ring

private lemma term_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (q : ℝ) (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c)
    (hce : ENNReal.ofReal (q - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal q) (ProbabilityTheory.gaussianReal 0 1) ^ 2 =
        ENNReal.ofReal c)
    (s y t x β : ℝ) (hst : s < t) (k : ℕ)
    (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hg : (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun v => rhoK k s y t x v / heat (t - s) (x - y)) :
    eLpNorm ((β ^ k • I k g : Lp ℝ 2 P) : Ω → ℝ) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt (rhoKNormCoefficient k) *
        (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ k) := by
  -- The normalized kernel vanishes outside the ordered time simplex.
  have hu : 0 ≤ t - s := (sub_pos.mpr hst).le
  have ho : ∀ᵐ v ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ StrictMono (fun i => (v i).1) → g v = 0 := by
    filter_upwards [hg] with v hv hn
    rw [hv]
    have hz : rhoK k s y t x v = 0 := by
      apply le_antisymm _ (rhoK_nonneg _ _ _ _ _ _)
      exact le_of_not_gt (fun h => hn ((rhoK_pos_iff _ _ _ _ _ _).mp h).2.1)
    rw [hz, zero_div]
  -- Insert the exact normalized squared kernel norm.
  have hcoeff : 0 ≤ rhoKNormCoefficient k := (rhoK_norm_coefficient_pos k).le
  have hnorm : eLpNorm (g : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2 =
      ENNReal.ofReal (rhoKNormCoefficient k * (t - s) ^ ((k : ℝ) / 2)) := by
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (Lp.aestronglyMeasurable g)
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at he
    rw [he]
    calc (∫⁻ v, ‖g v‖ₑ ^ (2 : ℕ)) =
        ∫⁻ v, ENNReal.ofReal ((rhoK k s y t x v / heat (t - s) (x - y)) ^ 2) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg] with v hv
          rw [hv, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      _ = _ := (memLp_and_lintegral_normalized_rhoK_sq k s y t x hst).2
  -- Apply the multiple-integral moment estimate and restore the temperature power.
  have hb := eLpNorm_multipleWienerIntegral_sq_le P W hW I hI q hq k g ho
  rw [hce, hnorm] at hb
  rw [eLpNorm_congr_ae (Lp.coeFn_smul (β ^ k) (I k g)), eLpNorm_const_smul]
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  calc (‖β ^ k‖ₑ * eLpNorm (I k g : Ω → ℝ) (ENNReal.ofReal q) P) ^ 2
      ≤ ‖β ^ k‖ₑ ^ 2 * ((ENNReal.ofReal c) ^ k *
        ENNReal.ofReal (rhoKNormCoefficient k * (t - s) ^ ((k : ℝ) / 2))) := by
          rw [mul_pow]
          exact mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal (Real.sqrt (rhoKNormCoefficient k) *
        (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ k) ^ 2 := by
      rw [Real.enorm_eq_ofReal_abs, abs_pow,
        ← ENNReal.ofReal_pow (pow_nonneg (abs_nonneg β) k) 2,
        ← ENNReal.ofReal_pow hc k,
        ← ENNReal.ofReal_mul (pow_nonneg hc k),
        ← ENNReal.ofReal_mul (sq_nonneg (|β| ^ k)),
        ← ENNReal.ofReal_pow (by positivity) 2]
      congr 1
      simp only [mul_pow]
      rw [Real.sq_sqrt hcoeff, pow_right_comm (Real.sqrt c) k 2,
        Real.sq_sqrt hc, quarter_sq _ hu k]
      ring

private lemma sum_norm_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (q : ℝ) (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c)
    (hce : ENNReal.ofReal (q - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal q) (ProbabilityTheory.gaussianReal 0 1) ^ 2 =
        ENNReal.ofReal c)
    (A : ℝ) (hA : 0 < A)
    (hAb : ∀ l : ℝ, 0 ≤ l →
      Summable (fun k => Real.sqrt (rhoKNormCoefficient k) * l ^ k) ∧
      (∑' k, Real.sqrt (rhoKNormCoefficient k) * l ^ k) ≤ A * Real.exp (A * l ^ 4))
    (s y t x β : ℝ) (V : Lp ℝ 2 P) (hst : s < t)
    (hV : HasChaosSeriesSum P I β
      (fun k v => rhoK k s y t x v / heat (t - s) (x - y)) V) :
    eLpNorm (fun ω => 1 + V ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((1 + A) * Real.exp
        (A * (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ 4)) := by
  classical
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let l := Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)
  have hl : 0 ≤ l := by dsimp [l]; positivity
  let B := (1 + A) * Real.exp (A * l ^ 4)
  obtain ⟨g, hg, hlim⟩ := hV
  let U := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)
  -- The triangle inequality and the coefficient series bound control each partial sum.
  have hbd (n : ℕ) : eLpNorm (fun ω => 1 + U n ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal B := by
    have hq1 : 1 ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal q) P = 1 := by
      rw [eLpNorm_const 1 (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith) (by exact NeZero.ne P), measure_univ]
      simp
    have hU : eLpNorm (U n : Ω → ℝ) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (A * Real.exp (A * l ^ 4)) := by
      rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)]
      refine (eLpNorm_sum_le hq1).trans ?_
      calc (∑ k ∈ Finset.Icc 1 n,
          eLpNorm ((β ^ k • I k (g k) : Lp ℝ 2 P) : Ω → ℝ) (ENNReal.ofReal q) P)
          ≤ ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.sqrt (rhoKNormCoefficient k) * l ^ k) := by
              exact Finset.sum_le_sum fun k hk =>
                term_bound P W hW I hI q hq c hc hce s y t x β hst k (g k)
                  (hg k (Finset.mem_Icc.mp hk).1)
        _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n, Real.sqrt (rhoKNormCoefficient k) * l ^ k) :=
              (ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)).symm
        _ ≤ ENNReal.ofReal (A * Real.exp (A * l ^ 4)) := by
              apply ENNReal.ofReal_le_ofReal
              exact ((hAb l hl).1.sum_le_tsum _ (fun k _ => by positivity)).trans (hAb l hl).2
    calc eLpNorm (fun ω => 1 + U n ω) (ENNReal.ofReal q) P
        ≤ eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal q) P +
          eLpNorm (U n : Ω → ℝ) (ENNReal.ofReal q) P := eLpNorm_add_le hq1
      _ ≤ 1 + ENNReal.ofReal (A * Real.exp (A * l ^ 4)) := by rw [h1]; gcongr
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have he : 1 ≤ Real.exp (A * l ^ 4) := Real.one_le_exp_iff.mpr (by positivity)
          dsimp [B]
          nlinarith
  -- Pass to an almost surely convergent subsequence of the L² limit.
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hae' : ∀ᵐ ω ∂P, Filter.Tendsto (fun i => 1 + U (ns i) ω)
      Filter.atTop (nhds (1 + V ω)) := by
    filter_upwards [hae] with ω hω
    exact Filter.Tendsto.const_add 1 hω
  have hf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal q)
    (fun i => aestronglyMeasurable_const.add (Lp.aestronglyMeasurable (U (ns i))))
    (fun ω => 1 + V ω) (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable V)) hae'
  exact hf.trans ((Filter.liminf_le_liminf
    (Filter.Eventually.of_forall fun i => hbd (ns i))).trans_eq (Filter.liminf_const _))

/-- The positive moment bound `eq:momexp` in `lem:mombd`, with one constant for all
probability spaces, white noises, and multiple-integral families. -/
theorem exists_chaos_sum_abs_moment_bound_uniform :
    ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ (s y t x β : ℝ) (V : Lp ℝ 2 P), s ≤ t →
      HasChaosSeriesSum P I β
        (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V →
      (∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ p ∂P) ≤
        ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (t - s))) := by
  intro p hp
  -- Choose the comparison order and all constants before the probability space.
  let q := max p 2
  have hq : 2 ≤ q := le_max_right _ _
  let ce := ENNReal.ofReal (q - 1) *
    eLpNorm (fun u : ℝ => u) (ENNReal.ofReal q) (ProbabilityTheory.gaussianReal 0 1) ^ 2
  have hcfin : ce ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ProbabilityTheory.memLp_id_gaussianReal'
      (ENNReal.ofReal q) ENNReal.ofReal_ne_top).ne)
  let c := ce.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hce : ce = ENNReal.ofReal c := (ENNReal.ofReal_toReal hcfin).symm
  obtain ⟨A, hA, hAb⟩ := exists_rhoK_norm_series_exp_bound
  let C := 1 + (1 + A) ^ p + p * A * c ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hAp : 0 ≤ (1 + A) ^ p := Real.rpow_nonneg (by linarith) _
  have hPc : 0 ≤ p * A * c ^ 2 := by positivity
  have hCp : (1 + A) ^ p ≤ C := by dsimp [C]; linarith
  have hCc : p * A * c ^ 2 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Ω m P W hW I hI s y t x β V hst hV
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- Compare orders, handling the diagonal by the normalized zero-time convention.
  have hnorm : eLpNorm (fun ω => 1 + V ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((1 + A) * Real.exp
        (A * (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ 4)) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (le_max_left p 2))).trans ?_
    rcases eq_or_lt_of_le hst with heq | hlt
    · subst t
      have hv0 := hasChaosSeriesSum_unique P I β _ V 0 hV
        (hasChaosSeriesSum_normalized_diagonal P I s y x β)
      rw [hv0]
      have haev : (fun ω => 1 + (0 : Lp ℝ 2 P) ω) =ᵐ[P] (fun _ => (1 : ℝ)) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
        simp only [hω, Pi.zero_apply, add_zero]
      rw [eLpNorm_congr_ae haev]
      rw [eLpNorm_const 1 (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith) (NeZero.ne P), measure_univ]
      simp only [enorm_one, ENNReal.one_rpow, mul_one, sub_self,
        Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, zero_pow (by decide : (4 : ℕ) ≠ 0),
        Real.exp_zero]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ 1 + A)
    · exact sum_norm_bound P W hW I hI q hq c hc hce A hA
        (fun l hl => (hAb l hl).1) s y t x β V hlt hV
  -- The fourth power of the series scale is c² β⁴ (t - s).
  have h4 : ((t - s) ^ (1 / 4 : ℝ)) ^ 4 = t - s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hst)]
    norm_num
  have hpow : (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ 4 =
      c ^ 2 * β ^ 4 * (t - s) := by
    rw [mul_pow, mul_pow, show (Real.sqrt c) ^ 4 = c ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hc],
      show |β| ^ 4 = β ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
      h4]
  -- Convert the seminorm bound to a moment and absorb its constants.
  have hint : (∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ p ∂P) =
      eLpNorm (fun ω => 1 + V ω) (ENNReal.ofReal p) P ^ p := by
    exact lintegral_ofReal_abs_rpow_eq_eLpNorm P
      (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable V)) hp
  rw [hint]
  refine (ENNReal.rpow_le_rpow hnorm hp.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul, hpow]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul hCp _ (Real.exp_nonneg _) hC.le
  apply Real.exp_le_exp.mpr
  have hu : 0 ≤ β ^ 4 * (t - s) := mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  nlinarith [mul_le_mul_of_nonneg_right hCc hu]

/-- The positive moment bound `eq:momexp` in `lem:mombd` on a fixed probability space. -/
theorem exists_chaos_sum_abs_moment_bound {Ω : Type*} [MeasurableSpace Ω] :
    ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ (s y t x β : ℝ) (V : Lp ℝ 2 P), s ≤ t →
      HasChaosSeriesSum P I β
        (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V →
      (∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ p ∂P) ≤
        ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (t - s))) := by
  intro p hp
  obtain ⟨C, hC, hbound⟩ := exists_chaos_sum_abs_moment_bound_uniform p hp
  exact ⟨C, hC, hbound Ω⟩

end GreensCDRP

end
