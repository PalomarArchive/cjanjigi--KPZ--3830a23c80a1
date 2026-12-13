module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import GreensCDRP.Chaos.Positivity.PolymerChaos
import GreensCDRP.Chaos.Positivity.PolymerKernelBound
import GreensCDRP.Chaos.Positivity.PolymerKernelLimit
import GreensCDRP.WalshChaos.ChaosIsometry
import GreensCDRP.WalshChaos.RhoKSnoc
import GreensCDRP.Analysis.RhoKCoefficient
import GreensCDRP.Analysis.RhoKCoefficientSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 093 intake: pos_Q2

Linear polymer partitions converge in L² to the normalized chaos sum at fixed positive duration (`lem:mombd`).

Origin: Run 090 (drafting), audited in Run 093 (group IPDb)
-/

open MeasureTheory RandomWalk Filter Topology
open scoped BigOperators ENNReal

@[expose] public section

namespace GreensCDRP

private lemma q2Cf_nonneg (k : ℕ) : 0 ≤ rhoKNormCoefficient k := (rhoK_norm_coefficient_pos k).le

private lemma q2Cf_le_one : ∀ k : ℕ, rhoKNormCoefficient k ≤ 1 ∧ rhoKNormCoefficient (k + 1) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_of_eq rhoK_norm_coefficient_zero, ?_⟩
    have h1 : (((0 + 1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
    have hs : Real.sqrt Real.pi ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt Real.pi_le_four
    unfold rhoKNormCoefficient
    rw [h1, Real.Gamma_one, pow_one, mul_one, div_le_one (by norm_num)]
    exact hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : rhoKNormCoefficient (k + 2) = rhoKNormCoefficient k / (2 * ((k : ℝ) + 1)) := rhoK_norm_coefficient_add_two k
    rw [show k + 1 + 1 = k + 2 by ring, hrec]
    have hpos : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc rhoKNormCoefficient k / (2 * ((k : ℝ) + 1)) ≤ rhoKNormCoefficient k := div_le_self (q2Cf_nonneg k) hpos
      _ ≤ 1 := ih.1

private lemma q2_summable_series (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
      Real.Gamma (((k : ℝ) + 1) / 2)) := by
  set y : ℝ := 2 * Real.sqrt Real.pi * x with hy
  have hy0 : 0 ≤ y := by positivity
  have hsum := summable_sqrt_rhoK_norm_coefficient 0 y
  simp only [pow_zero, one_mul] at hsum
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
  · have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    positivity
  · have heq : x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) =
        rhoKNormCoefficient k * y ^ k := by
      have hG : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      unfold rhoKNormCoefficient
      rw [Real.Gamma_one_half_eq, hy]
      field_simp
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0 k)
    have h1 := (q2Cf_le_one k).1
    have h0 := q2Cf_nonneg k
    change rhoKNormCoefficient k ≤ Real.sqrt (rhoKNormCoefficient k)
    rw [Real.le_sqrt h0 h0]
    nlinarith

/-- Fixed-duration convergence with an explicit summable majorant for every constant C ≥ 1 (`lem:mombd`). -/
theorem tendsto_polymerLinearPartition_L2 :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W →
    ∀ I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k, IsMultipleWienerIntegral P W k (I k)) →
    ∀ (τ β : ℝ) (V : Lp ℝ 2 P), 0 < τ →
      HasChaosSeriesSum P I β (fun k q => rhoK k 0 0 τ 0 q / heat τ 0) V →
      (∀ C : ℝ, 1 ≤ C →
        Summable (fun k : ℕ => C ^ (k + 1) * |β| ^ (2 * k) *
          τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
            Real.Gamma (((k : ℝ) + 1) / 2))) ∧
      Tendsto (fun n : ℕ => eLpNorm
        ((fun ω => polymerLinearPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) 2 P)
        atTop (𝓝 0) := by
  intro Ω _ P W hW I hI τ β V hτ hV
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- the majorant
  set Ak : ℕ → ℝ := fun k => τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
    Real.Gamma (((k : ℝ) + 1) / 2) with hAkdef
  have hAk0 : ∀ k, 0 ≤ Ak k := fun k => by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have h3 : 0 ≤ τ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hτ.le _
    simp only [hAkdef]
    positivity
  have hmaj : ∀ C : ℝ, 1 ≤ C →
      Summable (fun k : ℕ => C ^ (k + 1) * |β| ^ (2 * k) *
        τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
          Real.Gamma (((k : ℝ) + 1) / 2)) := by
    intro C hC
    have hx : 0 ≤ C * β ^ 2 * Real.sqrt τ := by
      have : (0 : ℝ) ≤ C := le_trans zero_le_one hC
      positivity
    refine ((q2_summable_series _ hx).mul_left C).congr fun k => ?_
    have hτk : τ ^ ((k : ℝ) / 2) = Real.sqrt τ ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
      ring_nf
    rw [hτk, pow_mul, sq_abs, mul_pow, mul_pow, pow_succ]
    ring
  refine ⟨hmaj, ?_⟩
  obtain ⟨C, hC, hL2⟩ := polymerKernel_norm_bound
  obtain ⟨gV, hgV, hlimV⟩ := hV
  -- the discrete kernel classes
  have hK := fun n k => polymerKernel_properties n k τ hτ
  set h : ℕ → (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) :=
    fun n k => (hK n k).2.1.toLp _ with hhdef
  have hh : ∀ n k, (h n k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] polymerKernel n k τ :=
    fun n k => MemLp.coeFn_toLp _
  -- pos_Q1 in these classes
  have hQ1 := fun n => (polymerLinearPartition_chaos_expansion Ω P W hW I hI n τ β hτ).2
    (h n) (fun k _ => hh n k)
  choose Qc hQc hQsum using hQ1
  -- the order-zero class is the constant one
  have hone : ∀ n, (I 0 (h n 0) : Ω → ℝ) =ᵐ[P] fun _ => 1 := by
    intro n
    have hA : ∀ i : Fin 0, MeasurableSet ((fun _ : Fin 0 => (Set.univ : Set (ℝ × ℝ))) i) :=
      fun i => i.elim0
    have hAf : ∀ i : Fin 0, volume ((fun _ : Fin 0 => (Set.univ : Set (ℝ × ℝ))) i) ≠ ∞ :=
      fun i => i.elim0
    have hAp : volume (Set.univ.pi fun _ : Fin 0 => (Set.univ : Set (ℝ × ℝ))) ≠ ∞ :=
      measure_ne_top _ _
    have heq : h n 0 = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) := by
      apply Lp.ext
      refine (hh n 0).trans ?_
      refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
      refine Filter.Eventually.of_forall fun q => ?_
      have h0 : polymerKernel n 0 τ = fun _ => 1 := (hK n 0).2.2.2.1 rfl
      simp [h0]
    have hprod := hI 0 (fun _ => Set.univ) hA hAf hAp (fun i => i.elim0)
    rw [heq]
    simpa using hprod
  -- notation
  set N : ℕ → ℕ := fun n => polymerLength n with hNdef
  have hN1 : ∀ n, 1 ≤ N n := fun n => by simp only [hNdef, polymerLength]; omega
  set d : ℕ → (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) :=
    fun n k => h n k - gV k with hddef
  set Aterm : ℕ → Lp ℝ 2 P := fun n =>
    ∑ k ∈ Finset.Icc 1 (N n - 1), β ^ k • I k (d n k) with hAdef
  set Bterm : ℕ → Lp ℝ 2 P := fun n =>
    (∑ k ∈ Finset.Icc 1 (N n - 1), β ^ k • I k (gV k)) - V with hBdef
  -- the split of the error
  have hsplit : ∀ n, Qc n - I 0 (h n 0) - V = Aterm n + Bterm n := by
    intro n
    have hIco : Finset.Ico 1 (N n) = Finset.Icc 1 (N n - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; have := hN1 n; omega
    have hr : ∑ k ∈ Finset.range (N n), β ^ k • I k (h n k) =
        β ^ 0 • I 0 (h n 0) + ∑ k ∈ Finset.Icc 1 (N n - 1), β ^ k • I k (h n k) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by have := hN1 n; omega), hIco]
    rw [hQsum n, hr, pow_zero, one_smul, hAdef, hBdef]
    simp only [hddef, map_sub, smul_sub, Finset.sum_sub_distrib]
    abel
  -- the support of the kernel differences
  have hsupp : ∀ n k, 1 ≤ k → ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ StrictMono (fun i => (p i).1) → d n k p = 0 := by
    intro n k hk
    filter_upwards [Lp.coeFn_sub (h n k) (gV k), hh n k, hgV k hk, (hK n k).2.2.1]
      with p h1 h2 h3 h4 hp
    simp only [hddef]
    rw [h1, Pi.sub_apply, h2, h3, h4 (fun H => hp H.2)]
    have hr : rhoK k 0 0 τ 0 p = 0 := by
      refine le_antisymm (not_lt.mp fun hpos => hp ((rhoK_pos_iff k 0 0 τ 0 p).mp hpos).2.1)
        (rhoK_nonneg k 0 0 τ 0 p)
    simp [hr]
  -- the norm of the discrete kernel difference tends to zero at each order
  have hdlim : ∀ k, 1 ≤ k → Tendsto (fun n => ‖d n k‖) atTop (𝓝 0) := by
    intro k hk
    have hL3 := tendsto_polymerKernel_L2 τ k hτ
    have heq : ∀ n, ‖d n k‖ = (eLpNorm
        (fun q => polymerKernel n k τ q - rhoK k 0 0 τ 0 q / heat τ 0) 2 volume).toReal := by
      intro n
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h n k) (gV k), hh n k, hgV k hk] with p h1 h2 h3
      simp only [hddef]
      rw [h1, Pi.sub_apply, h2, h3]
    simp_rw [heq]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL3
    rw [ENNReal.toReal_zero] at this
    exact this
  -- uniform bounds at each order
  have hhb : ∀ n k, ‖h n k‖ ≤ Real.sqrt (C ^ (k + 1) * Ak k) := by
    intro n k
    have hnorm : ‖h n k‖ = (eLpNorm (polymerKernel n k τ) 2 volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hh n k)]
    rw [hnorm]
    apply Real.le_sqrt_of_sq_le
    have := hL2 n k τ hτ
    simp only [hAkdef]
    calc (eLpNorm (polymerKernel n k τ) 2 volume).toReal ^ 2
        ≤ C ^ (k + 1) * τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
            Real.Gamma (((k : ℝ) + 1) / 2) := this
      _ = C ^ (k + 1) * (τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
            Real.Gamma (((k : ℝ) + 1) / 2)) := by ring
  have hgb : ∀ k, 1 ≤ k → ‖gV k‖ ≤ Real.sqrt (C ^ (k + 1) * Ak k) := by
    intro k hk
    have hlim : Tendsto (fun n => Real.sqrt (C ^ (k + 1) * Ak k) + ‖d n k‖) atTop
        (𝓝 (Real.sqrt (C ^ (k + 1) * Ak k) + 0)) := tendsto_const_nhds.add (hdlim k hk)
    rw [add_zero] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    calc ‖gV k‖ = ‖h n k - d n k‖ := by simp only [hddef, sub_sub_cancel]
      _ ≤ ‖h n k‖ + ‖d n k‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (C ^ (k + 1) * Ak k) + ‖d n k‖ := by gcongr; exact hhb n k
  have hdb : ∀ n k, 1 ≤ k → ‖d n k‖ ^ 2 ≤ 4 * (C ^ (k + 1) * Ak k) := by
    intro n k hk
    have h1 : ‖d n k‖ ≤ 2 * Real.sqrt (C ^ (k + 1) * Ak k) := by
      calc ‖d n k‖ ≤ ‖h n k‖ + ‖gV k‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (C ^ (k + 1) * Ak k) + Real.sqrt (C ^ (k + 1) * Ak k) :=
          add_le_add (hhb n k) (hgb k hk)
        _ = 2 * Real.sqrt (C ^ (k + 1) * Ak k) := by ring
    have hC0 : 0 ≤ C ^ (k + 1) * Ak k :=
      mul_nonneg (pow_nonneg (le_trans zero_le_one hC) _) (hAk0 k)
    calc ‖d n k‖ ^ 2 ≤ (2 * Real.sqrt (C ^ (k + 1) * Ak k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 * (C ^ (k + 1) * Ak k) := by rw [mul_pow, Real.sq_sqrt hC0]; norm_num
  -- Pythagoras for the finite chaos sum
  have hpyth : ∀ n, ‖Aterm n‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N n - 1), |β| ^ (2 * k) * ‖d n k‖ ^ 2 := by
    intro n
    simp only [hAdef]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right,
        inner_multipleWienerIntegral_of_strictMono P W hW I hI i (d n i) (d n i)
          (hsupp n i hi1) (hsupp n i hi1), real_inner_self_eq_norm_sq, pow_mul, sq_abs]
      ring
    · intro j hj hji
      rw [real_inner_smul_left, real_inner_smul_right,
        inner_multipleWienerIntegral_eq_zero_of_ne P W hW I hI i j (Ne.symm hji) (d n i) (d n j)
          (hsupp n i hi1) (hsupp n j (Finset.mem_Icc.mp hj).1)]
      ring
    · intro hi'; exact absurd hi hi'
  -- dominated convergence for the series
  set F : ℕ → ℕ → ℝ := fun n k =>
    if k ∈ Finset.Icc 1 (N n - 1) then |β| ^ (2 * k) * ‖d n k‖ ^ 2 else 0 with hFdef
  set bound : ℕ → ℝ := fun k => 4 * (C ^ (k + 1) * |β| ^ (2 * k) *
    τ ^ ((k : ℝ) / 2) * Real.Gamma (1 / 2) ^ (k + 1) /
      Real.Gamma (((k : ℝ) + 1) / 2)) with hbdef
  have hFsum : ∀ n, ∑ k ∈ Finset.Icc 1 (N n - 1), |β| ^ (2 * k) * ‖d n k‖ ^ 2 =
      ∑' k, F n k := by
    intro n
    rw [tsum_eq_sum (s := Finset.Icc 1 (N n - 1))]
    · exact Finset.sum_congr rfl fun k hk => by simp only [hFdef, ite_eq_left hk]
    · intro k hk; simp only [hFdef, ite_eq_right hk]
  have hFlim : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 0) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : ∀ n, F n 0 = 0 := fun n => by simp [hFdef]
      simp_rw [this]; exact tendsto_const_nhds
    · have hk1 : 1 ≤ k := hk
      have hup : Tendsto (fun n => |β| ^ (2 * k) * ‖d n k‖ ^ 2) atTop (𝓝 0) := by
        have := ((hdlim k hk1).pow 2).const_mul (|β| ^ (2 * k))
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => ?_) (fun n => ?_)
      · simp only [hFdef]; split_ifs <;> positivity
      · simp only [hFdef]; split_ifs
        · exact le_rfl
        · positivity
  have hFbound : ∀ n k, ‖F n k‖ ≤ bound k := by
    intro n k
    simp only [hFdef, hbdef]
    split_ifs with hk
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := hdb n k hk1
      calc |β| ^ (2 * k) * ‖d n k‖ ^ 2 ≤ |β| ^ (2 * k) * (4 * (C ^ (k + 1) * Ak k)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 4 * (C ^ (k + 1) * |β| ^ (2 * k) * τ ^ ((k : ℝ) / 2) *
              Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
            simp only [hAkdef]; ring
    · simp only [norm_zero]
      have := hAk0 k
      have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC
      have hb : 0 ≤ C ^ (k + 1) * |β| ^ (2 * k) * τ ^ ((k : ℝ) / 2) *
          Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) := by
        have e : C ^ (k + 1) * |β| ^ (2 * k) * τ ^ ((k : ℝ) / 2) *
            Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) =
            C ^ (k + 1) * |β| ^ (2 * k) * Ak k := by simp only [hAkdef]; ring
        rw [e]; positivity
      linarith
  have hTann := tendsto_tsum_of_dominated_convergence ((hmaj C hC).mul_left 4) hFlim
    (Filter.Eventually.of_forall hFbound)
  simp only [tsum_zero] at hTann
  have hAlim : Tendsto (fun n => ‖Aterm n‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖Aterm n‖ ^ 2) atTop (𝓝 0) := by
      have e : (fun n => ‖Aterm n‖ ^ 2) = fun n => ∑' k, F n k := by
        funext n; rw [hpyth n, hFsum n]
      rw [e]; exact hTann
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- the tail of the given chaos sum
  have hNlim : Tendsto (fun n => N n - 1) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_id
    simp only [hNdef, polymerLength, id]; omega
  have hBlim : Tendsto (fun n => ‖Bterm n‖) atTop (𝓝 0) := by
    have := (hlimV.comp hNlim).sub_const V
    rw [sub_self] at this
    have := this.norm
    simpa [hBdef, norm_zero, Function.comp_def] using this
  -- assembly
  have hfun : ∀ n, ((fun ω => polymerLinearPartition n (polymerCoupling n τ β)
      (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) =ᵐ[P]
      (Qc n - I 0 (h n 0) - V : Lp ℝ 2 P) := by
    intro n
    filter_upwards [Lp.coeFn_sub (Qc n - I 0 (h n 0)) V, Lp.coeFn_sub (Qc n) (I 0 (h n 0)),
      hQc n, hone n] with ω h1 h2 h3 h4
    rw [h1]
    simp only [Pi.sub_apply]
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h3, h4]
    ring
  have hbound : ∀ n, eLpNorm ((fun ω => polymerLinearPartition n (polymerCoupling n τ β)
      (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) 2 P ≤
      ENNReal.ofReal (‖Aterm n‖ + ‖Bterm n‖) := by
    intro n
    rw [eLpNorm_congr_ae (hfun n), ← Lp.enorm_def, hsplit n, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  have hsum : Tendsto (fun n => ENNReal.ofReal (‖Aterm n‖ + ‖Bterm n‖)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hAlim.add hBlim)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => zero_le) hbound

end GreensCDRP

end
