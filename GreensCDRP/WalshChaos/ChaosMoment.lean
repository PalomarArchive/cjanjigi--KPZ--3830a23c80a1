module

public import GreensCDRP.WalshChaos.ChaosMomentApproximation
public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Walsh.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import GreensCDRP.MeasureTheory.BoxDensity
import GreensCDRP.MeasureTheory.L2Sections
import GreensCDRP.MeasureTheory.SectionLift
import GreensCDRP.Noise.PastNoiseCompatible
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.WalshChaos.MultipleIntegralSucc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Moment bounds for multiple integrals of time-ordered kernels

Interface of helper item X4b (Run 035 plan revision 2.1, §4.3, row X4b). Let `W` be a white noise,
`(I_k)` a family of multiple Wiener–Itô integrals (as in `IsNormalizedGreenField`), `p ≥ 2` real, and
`c_p = (p - 1) γ_p²` with `γ_p = ‖N(0,1)‖_{L^p}`, the constant of the moment inequality (W14, W15),
written in `ℝ≥0∞` with no `toReal`. Kernels are time-ordered when they vanish almost everywhere
off `{t_1 < ⋯ < t_k}` (time first in each pair).
* **The chaos `p`-bound:** `‖I_k F‖²_{L^p} ≤ c_p^k ‖F‖²` for time-ordered `F ∈ L²((ℝ²)^k)`.
* **The sectionwise integral `Φ_k F`** of a time-ordered `F ∈ L²((ℝ²)^{k+1})`, that is, any
  `X ∈ L²(ℙ ⊗ dr dz)` whose sections are `X(·, y) = I_k(F(Fin.snoc · y))` for almost every `y`
  (X3b gives one in `𝒫₂`): its `M, p` norm satisfies `‖X‖²_{M,p} ≤ c_p^k ‖F‖²`, and, when `F`
  vanishes off `{s < t_1 < ⋯ < t_{k+1}}`, `X` is the limit in the `M, p` norm of finite sums of
  elementary integrands from `s` with coefficients in `L^p(ℙ)`, for every filtration compatible
  with `W` from `s`. This is the hypothesis `hXn`, `hconv` of W15.

Proof (route): induction on `k`. For `k = 0`, `I_0 c = c`. Given the bound at order `k`, the
second statement follows: the sections of `X` are `I_k` of time-ordered kernels, and their squared
`L^p` norms integrate to at most `c_p^k ‖F‖²` (Fubini along `Fin.snoc`, X2a). For the third, the
indicators of boxes inside `{s < t_1 < ⋯ < t_{k+1}}` span a dense subspace of the kernels
vanishing off that set (X1b); the sectionwise integral of such a box indicator is the elementary
integrand `∏_{i<k} W(1_{R_i}) · 1_{R_k}`, whose coefficient is `G_{a_k}`-measurable and in `L^p` by
the bound at order `k`; the second statement, applied to differences, gives convergence. For the
bound at order `k + 1`: truncate `F` to `{t_1 > -m}`; X3b with the past-noise family from `-m`
(W4a) and its Walsh integral (W6) writes `I_{k+1}` of the truncation as `J X`; W15 with the
approximation gives `‖J X‖²_p ≤ c_p ‖X‖²_{M,p} ≤ c_p^{k+1} ‖F‖²`; let `m → ∞` (an almost surely
convergent subsequence and Fatou's lemma).
-/

@[expose] public section

namespace GreensCDRP

open ChaosMoment

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The order `0`: `‖I_0 F‖_{L^r} ≤ ‖F‖_{L²}`; both are `|F(pt)|`. -/
private lemma eLpNorm_multipleWienerIntegral_zero_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I0 : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI0 : IsMultipleWienerIntegral P W 0 I0) (r : ℝ≥0∞) (hr : r ≠ 0)
    (F : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ))) :
    eLpNorm (I0 F : Ω → ℝ) r P ≤ eLpNorm (F : (Fin 0 → ℝ × ℝ) → ℝ) 2 volume := by
  obtain ⟨one, hone, hI0'⟩ := exists_multipleWienerIntegral_zero_eq_smul P W I0 hI0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (F : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0) := ⟨_, rfl⟩
  have hFc : (F : (Fin 0 → ℝ × ℝ) → ℝ) = fun _ => c := by
    funext v
    rw [hc, Subsingleton.elim v (fun i => i.elim0)]
  have hIF : I0 F = c • one := hI0' F c (ae_of_all _ fun v => congrFun hFc v)
  have hvol : (volume : Measure (Fin 0 → ℝ × ℝ)) Set.univ = 1 := by
    rw [← Set.pi_univ, volume_pi_pi]
    simp
  have hae : (I0 F : Ω → ℝ) =ᵐ[P] fun _ => c := by
    rw [hIF]
    filter_upwards [Lp.coeFn_smul c one, hone] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  have hv0 : (volume : Measure (Fin 0 → ℝ × ℝ)) ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, hvol]
    exact one_ne_zero
  rw [eLpNorm_congr_ae hae, eLpNorm_const c hr (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, hFc, eLpNorm_const c two_ne_zero hv0, hvol, ENNReal.one_rpow]

/-- The constant `(p - 1) ‖N(0,1)‖²_{L^p}` is finite. -/
private lemma momentConst_ne_top (p : ℝ) :
    ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2
      ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top
    (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)

/-- The chaos `p`-bound at order `k + 1` from the bound at order `k`. -/
private lemma eLpNorm_multipleWienerIntegral_succ_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (p : ℝ) (hp : 2 ≤ p) (C : ℝ≥0∞)
    (hC : ENNReal.ofReal (p - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 = C) (k : ℕ)
    (hA : ∀ F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      (∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (u i).1) → F u = 0) →
      eLpNorm (I k F : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
        C ^ k * eLpNorm (F : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ StrictMono (fun i => (v i).1) → F v = 0) :
    eLpNorm (I (k + 1) F : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
      C ^ (k + 1) * eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hCtop : C ≠ ⊤ := by
    rw [← hC]
    exact momentConst_ne_top p
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞,
      B = C ^ (k + 1) * eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 := ⟨_, rfl⟩
  -- The truncations `F 1_{t_1 > -m}`.
  have hS : ∀ m : ℕ, MeasurableSet {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1} :=
    fun m => measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply 0))
  obtain ⟨Fm, hFmdef⟩ : ∃ Fm : ℕ → Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      Fm = fun m => ((Lp.memLp F).indicator (hS m)).toLp _ := ⟨_, rfl⟩
  have hFm : ∀ m, (Fm m : (Fin (k + 1) → ℝ × ℝ) → ℝ) =ᵐ[volume]
      {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1}.indicator
        (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) := by
    intro m
    rw [hFmdef]
    exact MemLp.coeFn_toLp _
  -- The bound for each truncation: X3b, the approximation, W15 and the section bound.
  have hbd : ∀ m, eLpNorm (I (k + 1) (Fm m) : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤ B := by
    intro m
    have hG := isNoiseCompatible_noiseSigma_bot P W hW (-(m : ℝ))
    obtain ⟨J, hJ⟩ := (existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW _ _ hG).exists
    have hFms : ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ (-(m : ℝ) < (v 0).1 ∧ StrictMono fun i => (v i).1) → Fm m v = 0 := by
      filter_upwards [hFm m, hF] with v h1 h2 hnot
      rw [h1]
      by_cases hv : v ∈ {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1}
      · rw [Set.indicator_of_mem hv]
        exact h2 fun hmono => hnot ⟨hv, hmono⟩
      · exact Set.indicator_of_notMem hv _
    have hFmo : ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ StrictMono (fun i => (v i).1) → Fm m v = 0 := by
      filter_upwards [hFms] with v hv hnot
      exact hv fun h => hnot h.2
    obtain ⟨X, hXsec, hXJ⟩ := exists_walsh_eq_multipleWienerIntegral_succ P W _ _ hG J hJ k
      (I k) (hI k) (I (k + 1)) (hI (k + 1)) (Fm m) hFms
    obtain ⟨Xn, hXn, hconv⟩ := exists_tendsto_of_sections P W _ _ hG k (I k) (hI k)
      (ENNReal.ofReal p) (C ^ k) (ENNReal.pow_ne_top hCtop) hA (Fm m) hFms _ hXsec
    have h15 := eLpNorm_walshIntegral_sq_le_of_tendsto P W hW _ _ hG J hJ p hp X Xn hXn hconv
    have hXb := walshMNormSq_le_of_sections P k (I k) (ENNReal.ofReal p) (C ^ k)
      (ENNReal.pow_ne_top hCtop) hA (Fm m) hFmo _ hXsec
    have hle : eLpNorm (Fm m : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ≤
        eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume := by
      rw [eLpNorm_congr_ae (hFm m)]
      exact eLpNorm_indicator_le _ (hS m)
    calc eLpNorm (I (k + 1) (Fm m) : Ω → ℝ) (ENNReal.ofReal p) P ^ 2
        = eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 := by rw [hXJ]
      _ ≤ C * walshMNormSq P (ENNReal.ofReal p) X := by
          rw [← hC]
          exact h15
      _ ≤ C * (C ^ k * eLpNorm (Fm m : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2) := by gcongr
      _ ≤ C * (C ^ k * eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2) := by gcongr
      _ = B := by
          rw [hB]
          ring
  -- The truncations converge to `F` in `L²` (dominated convergence).
  have hlim : Tendsto Fm atTop (𝓝 F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    obtain ⟨g, hgdef⟩ : ∃ g : (Fin (k + 1) → ℝ × ℝ) → ℝ≥0∞,
        g = fun v => ‖(F : (Fin (k + 1) → ℝ × ℝ) → ℝ) v‖ₑ ^ (2 : ℝ) := ⟨_, rfl⟩
    have hc : ∀ m : ℕ, eLpNorm ((Fm m : (Fin (k + 1) → ℝ × ℝ) → ℝ) -
        (F : (Fin (k + 1) → ℝ × ℝ) → ℝ)) 2 volume =
        (∫⁻ v, {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1}ᶜ.indicator g v) ^ (1 / 2 : ℝ) := by
      intro m
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)), ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hFm m] with v hv
      rw [Pi.sub_apply, hv, hgdef]
      by_cases h : v ∈ {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1}
      · rw [Set.indicator_of_mem h, sub_self, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h),
          enorm_zero, ENNReal.zero_rpow_of_pos two_pos]
      · rw [Set.indicator_of_notMem h, zero_sub, Set.indicator_of_mem (Set.mem_compl h),
          enorm_neg]
    have hgm : Measurable g := by
      rw [hgdef]
      exact (Lp.stronglyMeasurable F).measurable.enorm.pow_const _
    have hgfin : ∫⁻ v, g v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)) ≠ ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top F).lt_top
      rw [ENNReal.toReal_ofNat] at h
      rw [hgdef]
      exact h.ne
    have h0 : Tendsto (fun m : ℕ => ∫⁻ v,
        {v : Fin (k + 1) → ℝ × ℝ | -(m : ℝ) < (v 0).1}ᶜ.indicator g v) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) g
        (fun m => hgm.indicator (hS m).compl)
        (fun m => ae_of_all _ (Set.indicator_le_self _ g)) hgfin (ae_of_all _ fun v => ?_)
      · rw [lintegral_zero] at h
        exact h
      · obtain ⟨N, hN⟩ := exists_nat_gt (-(v 0).1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        rw [Set.indicator_of_notMem]
        intro hc
        apply hc
        show -(m : ℝ) < (v 0).1
        have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 hm
        linarith
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    exact h1.congr fun m => (hc m).symm
  -- An almost surely convergent subsequence, and Fatou's lemma.
  have hIlim : Tendsto (fun m => I (k + 1) (Fm m)) atTop (𝓝 (I (k + 1) F)) :=
    ((I (k + 1)).continuous.tendsto F).comp hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hIlim).exists_seq_tendsto_ae
  have hFatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun i => Lp.aestronglyMeasurable (I (k + 1) (Fm (ns i)))) (I (k + 1) F : Ω → ℝ)
    (Lp.aestronglyMeasurable _) hae
  have hbd' : ∀ m, eLpNorm (I (k + 1) (Fm m) : Ω → ℝ) (ENNReal.ofReal p) P ≤
      B ^ (1 / 2 : ℝ) := by
    intro m
    calc eLpNorm (I (k + 1) (Fm m) : Ω → ℝ) (ENNReal.ofReal p) P
        = (eLpNorm (I (k + 1) (Fm m) : Ω → ℝ) (ENNReal.ofReal p) P ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ B ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hbd m) (by norm_num)
  have hlimb : eLpNorm (I (k + 1) F : Ω → ℝ) (ENNReal.ofReal p) P ≤ B ^ (1 / 2 : ℝ) :=
    hFatou.trans ((liminf_le_liminf (Eventually.of_forall fun i => hbd' (ns i))).trans_eq
      (liminf_const _))
  rw [← hB]
  calc eLpNorm (I (k + 1) F : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤ (B ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = B := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- X4b, the chaos `p`-bound: for a white noise `W`, a family `(I_k)` of multiple Wiener–Itô
integrals, a real `p ≥ 2` and `F ∈ L²((ℝ²)^k)` vanishing almost everywhere off
`{t_1 < ⋯ < t_k}`, `‖I_k F‖²_{L^p} ≤ ((p - 1) ‖N(0,1)‖²_{L^p})^k ‖F‖²_{L²}` (`eq:SHEchaos`). -/
theorem eLpNorm_multipleWienerIntegral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (p : ℝ) (hp : 2 ≤ p) (k : ℕ)
    (F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hF : ∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (q i).1) → F q = 0) :
    eLpNorm (I k F : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
      (ENNReal.ofReal (p - 1) *
          eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2) ^ k *
        eLpNorm (F : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hmain : ∀ (k : ℕ) (F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (q i).1) → F q = 0) →
      eLpNorm (I k F : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
        (ENNReal.ofReal (p - 1) *
            eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2) ^ k *
          eLpNorm (F : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro F _
      rw [pow_zero, one_mul]
      have hp0 : ENNReal.ofReal p ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        linarith
      gcongr
      exact eLpNorm_multipleWienerIntegral_zero_le P W (I 0) (hI 0) _ hp0 F
    | succ k ih =>
      exact eLpNorm_multipleWienerIntegral_succ_sq_le P W hW I hI p hp _ rfl k ih
  exact hmain k F hF

/-- X4b, the `M, p` norm of the sectionwise integral: for a white noise `W`, a family `(I_k)` of
multiple Wiener–Itô integrals, a real `p ≥ 2`, `F ∈ L²((ℝ²)^{k+1})` vanishing almost everywhere
off `{t_1 < ⋯ < t_{k+1}}`, and `X ∈ L²(ℙ ⊗ dr dz)` whose section `X(·, y)` is, for almost every
`y ∈ ℝ²`, almost surely `I_k(F_y)`, where `F_y ∈ L²((ℝ²)^k)` is the section
`u ↦ F(Fin.snoc u y)`: `‖X‖²_{M,p} ≤ ((p - 1) ‖N(0,1)‖²_{L^p})^k ‖F‖²_{L²}` (`eq:SHEchaos`). -/
theorem walshMNormSq_le_of_ae_section_eq_multipleWienerIntegral {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (p : ℝ) (hp : 2 ≤ p) (k : ℕ)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ q ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ StrictMono (fun i => (q i).1) → F q = 0)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
      ((fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (I k Fy : Ω → ℝ))) :
    walshMNormSq P (ENNReal.ofReal p) X ≤
      (ENNReal.ofReal (p - 1) *
          eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2) ^ k *
        eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 :=
  walshMNormSq_le_of_sections P k (I k) (ENNReal.ofReal p) _
    (ENNReal.pow_ne_top (momentConst_ne_top p))
    (fun F' hF' => eLpNorm_multipleWienerIntegral_sq_le P W hW I hI p hp k F' hF') F hF X hX

/-- X4b, approximation of the sectionwise integral by elementary sums with coefficients in
`L^p`: for a white noise `W`, a filtration `G` compatible with `W` from `s`, a family `(I_k)` of
multiple Wiener–Itô integrals, a real `p ≥ 2`, `F ∈ L²((ℝ²)^{k+1})` vanishing almost everywhere
off `{s < t_1 < ⋯ < t_{k+1}}`, and `X ∈ L²(ℙ ⊗ dr dz)` whose section `X(·, y)` is, for almost
every `y ∈ ℝ²`, almost surely `I_k(F_y)`, where `F_y` is the section `u ↦ F(Fin.snoc u y)`: some
finite sums `X_n` of elementary integrands from `s` with coefficients in `L^p(ℙ)` converge to `X`
in the `M, p` norm (`eq:SHEchaos`). -/
theorem exists_tendsto_walshMNormSq_sub_of_ae_section_eq_multipleWienerIntegral {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (p : ℝ) (hp : 2 ≤ p) (k : ℕ)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ q ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ (s < (q 0).1 ∧ StrictMono fun i => (q i).1) → F q = 0)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
      ((fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (I k Fy : Ω → ℝ))) :
    ∃ Xn : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      (∀ n, Xn n ∈ Submodule.span ℝ (walshElementaryIntegrands P s G (ENNReal.ofReal p))) ∧
      Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p) (Xn n - X)) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  exact exists_tendsto_of_sections P W s G hG k (I k) (hI k) (ENNReal.ofReal p) _
    (ENNReal.pow_ne_top (momentConst_ne_top p))
    (fun F' hF' => eLpNorm_multipleWienerIntegral_sq_le P W hW I hI p hp k F' hF') F hF X hX

end GreensCDRP

end
