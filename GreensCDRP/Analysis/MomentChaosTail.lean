module

public import GreensCDRP.Analysis.MomentKernelNorm
public import GreensCDRP.Analysis.RhoKCoefficientSeries
public import GreensCDRP.Analysis.RhoKCoefficientGrowth
public import GreensCDRP.WalshChaos.ChaosMoment
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Run 071 item mom_M1: the normalized chaos-series tail in `L^p`

Calibration written by the Run 074 intake audit IMa. The per-order bound is the landed R2-M
proof's private `term_bound` (`GreensCDRP/WalshChaos/ChaosSumMoment.lean`), with KN-N's norm
taken from mom_M0; the tail is passed to the `L²` limit along an almost surely convergent
subsequence by Fatou's lemma. This version proves the variant interface
`fix-M1-interface.lean.txt`, in which each shifted tail series carries its own `Summable`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace GreensCDRP

private lemma quarter_sq_tail (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    ((u ^ (1 / 4 : ℝ)) ^ k) ^ 2 = u ^ ((k : ℝ) / 2) := by
  rw [← pow_mul, ← Real.rpow_mul_natCast hu]
  congr 1
  push_cast
  ring

/-- The per-order bound `‖β^k I_k(f_k)‖_p ≤ √a_k (√c |β| (t-s)^{1/4})^k`. -/
private lemma eLpNorm_normalized_term_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (q : ℝ) (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c)
    (hce : ENNReal.ofReal (q - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal q) (gaussianReal 0 1) ^ 2 =
        ENNReal.ofReal c)
    (s y t x β : ℝ) (hst : s < t) (k : ℕ)
    (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hg : (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun v => rhoK k s y t x v / heat (t - s) (x - y)) :
    eLpNorm ((β ^ k • I k g : Lp ℝ 2 P) : Ω → ℝ) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
        (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ k) := by
  have hu : 0 ≤ t - s := (sub_pos.mpr hst).le
  have hA0 := (rhoK_norm_coefficient_pos k).le
  have ho : ∀ᵐ v ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ StrictMono (fun i => (v i).1) → g v = 0 := by
    filter_upwards [hg] with v hv hn
    rw [hv]
    have hz : rhoK k s y t x v = 0 := by
      apply le_antisymm _ (rhoK_nonneg _ _ _ _ _ _)
      exact le_of_not_gt (fun h => hn ((rhoK_pos_iff _ _ _ _ _ _).mp h).2.1)
    rw [hz, zero_div]
  have hnorm : eLpNorm (g : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2 =
      ENNReal.ofReal (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) * (t - s) ^ ((k : ℝ) / 2)) := by
    rw [eLpNorm_congr_ae hg]
    exact (memLp_eLpNorm_normalized_rhoK k s y t x hst).2
  have hb := eLpNorm_multipleWienerIntegral_sq_le P W hW I hI q hq k g ho
  rw [hce, hnorm] at hb
  rw [eLpNorm_congr_ae (Lp.coeFn_smul (β ^ k) (I k g)), eLpNorm_const_smul]
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  calc (‖β ^ k‖ₑ * eLpNorm (I k g : Ω → ℝ) (ENNReal.ofReal q) P) ^ 2
      ≤ ‖β ^ k‖ₑ ^ 2 * ((ENNReal.ofReal c) ^ k *
        ENNReal.ofReal (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) * (t - s) ^ ((k : ℝ) / 2))) := by
          rw [mul_pow]
          exact mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal (Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
        (Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)) ^ k) ^ 2 := by
      rw [Real.enorm_eq_ofReal_abs, abs_pow,
        ← ENNReal.ofReal_pow (pow_nonneg (abs_nonneg β) k) 2,
        ← ENNReal.ofReal_pow hc k,
        ← ENNReal.ofReal_mul (pow_nonneg hc k),
        ← ENNReal.ofReal_mul (sq_nonneg (|β| ^ k)),
        ← ENNReal.ofReal_pow (by positivity) 2]
      congr 1
      simp only [mul_pow]
      rw [Real.sq_sqrt hA0, pow_right_comm (Real.sqrt c) k 2,
        Real.sq_sqrt hc, quarter_sq_tail _ hu k]
      ring

/-- One tail estimate for every normalized chaos sum and every finite head. -/
theorem normalized_chaos_sum_lp_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (p s y t x β : ℝ) (V : Lp ℝ 2 P) (hp : 2 ≤ p) (hst : s < t)
    (hV : HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V) :
    let a : ℕ → ℝ := fun k => Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))
    let c : ℝ := (p - 1) *
      (eLpNorm (fun z : ℝ => z) (ENNReal.ofReal p) (gaussianReal 0 1)).toReal ^ 2
    let l : ℝ := Real.sqrt c * |β| * (t - s) ^ (1 / 4 : ℝ)
    ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      (∀ k, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun q => rhoK k s y t x q / heat (t - s) (x - y)) ∧
      ∀ N : ℕ,
        Summable (fun k : ℕ => Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) ∧
        MemLp (fun ω => (V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k)) ω)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k)) ω)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (∑' k : ℕ,
            Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) := by
  intro a c l
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hu : 0 ≤ t - s := (sub_pos.mpr hst).le
  have hefin : eLpNorm (fun z : ℝ => z) (ENNReal.ofReal p) (gaussianReal 0 1) ≠ ⊤ :=
    (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne
  have hc : 0 ≤ c := mul_nonneg (by linarith) (sq_nonneg _)
  have hce : ENNReal.ofReal (p - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 =
        ENNReal.ofReal c := by
    rw [show c = (p - 1) *
      (eLpNorm (fun z : ℝ => z) (ENNReal.ofReal p) (gaussianReal 0 1)).toReal ^ 2 from rfl,
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hefin]
  have hl : 0 ≤ l :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg hu _)
  have hsum : Summable (fun k : ℕ => Real.sqrt (a k) * l ^ k) := by
    have h := summable_sqrt_rhoK_norm_coefficient 0 l
    simp only [pow_zero, one_mul] at h
    exact h
  obtain ⟨g, hg, hlim⟩ := hV
  refine ⟨g, hg, fun N => ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsumN : Summable (fun k : ℕ => Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) := by
    have h := (summable_nat_add_iff (N + 1)).2 hsum
    simp only [← add_assoc] at h
    exact h
  -- The per-order bound.
  have hterm : ∀ k, 1 ≤ k →
      eLpNorm ((β ^ k • I k (g k) : Lp ℝ 2 P) : Ω → ℝ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (a k) * l ^ k) := fun k hk =>
    eLpNorm_normalized_term_le P W hW I hI p hp c hc hce s y t x β hst k (g k) (hg k hk)
  -- The tail partial sums.
  have hTS : ∀ m : ℕ, (∑ j ∈ Finset.range m,
      β ^ (j + N + 1) • I (j + N + 1) (g (j + N + 1))) =
        (∑ k ∈ Finset.Icc 1 (m + N), β ^ k • I k (g k)) -
          ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show m + 1 + N = m + N + 1 by omega,
        Finset.sum_Icc_succ_top (by omega)]
      abel
  have hTlim : Filter.Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m,
      β ^ (j + N + 1) • I (j + N + 1) (g (j + N + 1))) Filter.atTop
      (nhds (V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k))) :=
    (((Filter.tendsto_add_atTop_iff_nat N).2 hlim).sub_const
      (∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k))).congr fun m => (hTS m).symm
  have hTbd : ∀ m : ℕ, eLpNorm ((∑ j ∈ Finset.range m,
      β ^ (j + N + 1) • I (j + N + 1) (g (j + N + 1)) : Lp ℝ 2 P) : Ω → ℝ)
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) := by
    intro m
    rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc (∑ j ∈ Finset.range m, eLpNorm ((β ^ (j + N + 1) •
          I (j + N + 1) (g (j + N + 1)) : Lp ℝ 2 P) : Ω → ℝ) (ENNReal.ofReal p) P)
        ≤ ∑ j ∈ Finset.range m,
            ENNReal.ofReal (Real.sqrt (a (j + N + 1)) * l ^ (j + N + 1)) :=
          Finset.sum_le_sum fun j _ => hterm (j + N + 1) (by omega)
      _ = ENNReal.ofReal (∑ j ∈ Finset.range m,
            Real.sqrt (a (j + N + 1)) * l ^ (j + N + 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hsumN.sum_le_tsum _ fun j _ =>
            mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _))
  -- Fatou along an almost surely convergent subsequence.
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
  have hf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun i => Lp.aestronglyMeasurable (∑ j ∈ Finset.range (ns i),
      β ^ (j + N + 1) • I (j + N + 1) (g (j + N + 1))))
    ((V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k) : Lp ℝ 2 P) : Ω → ℝ)
    (Lp.aestronglyMeasurable _) hae
  have hbound : eLpNorm ((V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k) : Lp ℝ 2 P) : Ω → ℝ)
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) :=
    hf.trans ((Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun i => hTbd (ns i))).trans_eq (Filter.liminf_const _))
  exact ⟨hsumN, hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end GreensCDRP

end
