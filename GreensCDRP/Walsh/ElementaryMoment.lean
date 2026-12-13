module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Walsh.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.ConditionalGaussian
import GreensCDRP.Walsh.GridForm
import GreensCDRP.Walsh.GridIntegral
import GreensCDRP.Walsh.MartingaleMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# W14: the moment inequality for elementary sums

Interface of helper item W14 (Run 035 plan, revision 2.1, §4.2, row W14; the shape
`eLpNorm_walsh_sq_le_of_mem_span` of `runs/035/reviews/fprobe/fprobe4.lean.txt`, L1-T5). Let `W`
be a white noise, `G` a filtration compatible with `W` from time `s`, `J` a Walsh integral, and
`p ≥ 2` real. For every finite sum `X` of elementary integrands `Y 1_{(a,b] × B}` whose
coefficients `Y` lie in `L^p(ℙ)`,

`‖J(X)‖²_{L^p(ℙ)} ≤ (p - 1) γ_p² ‖X‖²_{M,p}`, with `γ_p = ‖N(0,1)‖_{L^p}` and
`‖X‖²_{M,p} = ∫∫ ‖X(·, r, z)‖²_{L^p(ℙ)} dr dz` (`walshMNormSq`, D0),

in `ℝ≥0∞`. This is the Minkowski form of the moment inequality that replaces "BDG, then Hölder"
in the printed moment lemmas (Run 035 decision on Q3; plan §6, PD1). Proof: the grid form of
`X` (W12b), the integral and the norm of a grid form (W13), conditionally Gaussian increments
for each time step (W11), Minkowski's inequality in `L^{p/2}(ℙ)`, and the martingale-difference
inequality (W9). Its consumer is W15.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The `L^p` norm of `D` from the conditionally Gaussian identity
`𝔼|D|^p = γ_p^p 𝔼[g^{p/2}]`: `‖D‖²_p = γ_p² ‖g‖_{p/2}`. -/
private lemma eLpNorm_sq_eq_of_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : ℝ) (hp : 2 ≤ p) (D g : Ω → ℝ) (hD : AEStronglyMeasurable D P)
    (hg : AEStronglyMeasurable g P) (hg0 : ∀ ω, 0 ≤ g ω)
    (h : ∫⁻ ω, ‖D ω‖ₑ ^ p ∂P =
      (∫⁻ u, ‖u‖ₑ ^ p ∂(gaussianReal 0 1)) * ∫⁻ ω, ENNReal.ofReal (g ω) ^ (p / 2) ∂P) :
    eLpNorm D (ENNReal.ofReal p) P ^ 2 =
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        eLpNorm g (ENNReal.ofReal (p / 2)) P := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p / 2 := by linarith
  have hg' : ∫⁻ ω, ‖g ω‖ₑ ^ (p / 2) ∂P = ∫⁻ ω, ENNReal.ofReal (g ω) ^ (p / 2) ∂P :=
    lintegral_congr fun ω => by rw [Real.enorm_of_nonneg (hg0 ω)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hD,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      (measurable_id' : Measurable fun u : ℝ => u).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp2).ne'
      ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hp2.le, h, hg',
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 2
  push_cast
  field_simp

/-- Minkowski's inequality in `L^{p/2}`: `‖∑_l v_l c_l²‖_{p/2} ≤ ∑_l v_l ‖c_l‖²_p`. -/
private lemma eLpNorm_sum_sq_mul_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ)
    (hp : 2 ≤ p) (L : ℕ) (c : Fin L → Ω → ℝ) (hc : ∀ l, AEStronglyMeasurable (c l) P)
    (v : Fin L → ℝ) (hv : ∀ l, 0 ≤ v l) :
    eLpNorm (fun ω => ∑ l, c l ω ^ 2 * v l) (ENNReal.ofReal (p / 2)) P ≤
      ∑ l, eLpNorm (c l) (ENNReal.ofReal p) P ^ 2 * ENNReal.ofReal (v l) := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfun : (fun ω => ∑ l, c l ω ^ 2 * v l) = ∑ l, fun ω => c l ω ^ 2 * v l := by
    funext ω
    simp [Finset.sum_apply]
  rw [hfun]
  refine (eLpNorm_sum_le h1).trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)
  have hfl : (fun ω => c l ω ^ 2 * v l) = v l • fun ω => ‖c l ω‖ ^ (2 : ℝ) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_comm]
  rw [hfl, eLpNorm_const_smul, eLpNorm_norm_rpow _ (hc l) two_pos, Real.enorm_of_nonneg (hv l),
    ← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ _ two_ne_zero, ENNReal.rpow_two,
    mul_comm]

/-- One time step: `‖∑_l c_l W(1_{R_l})‖²_p ≤ γ_p² ∑_l ‖c_l‖²_p |R_l|` for `G_t`-measurable
`c_l` and pairwise disjoint Borel cells `R_l ⊆ [t, ∞) × ℝ` of finite measure (W11 and
Minkowski's inequality in `L^{p/2}`). -/
private lemma eLpNorm_sum_mul_noise_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (p : ℝ) (hp : 2 ≤ p) (t : ℝ) (ht : s ≤ t) (L : ℕ)
    (c : Fin L → Ω → ℝ) (hc : ∀ l, Measurable[G t ht] (c l)) (R : Fin L → Set (ℝ × ℝ))
    (hR : ∀ l, MeasurableSet (R l)) (hRf : ∀ l, (volume : Measure (ℝ × ℝ)) (R l) ≠ ∞)
    (hRd : Pairwise (Function.onFun Disjoint R)) (hRt : ∀ l, ∀ q ∈ R l, t ≤ q.1) :
    eLpNorm (fun ω => ∑ l, c l ω * W (indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ)) ω)
        (ENNReal.ofReal p) P ^ 2 ≤
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        ∑ l, eLpNorm (c l) (ENNReal.ofReal p) P ^ 2 * (volume : Measure (ℝ × ℝ)) (R l) := by
  have hf : ∀ l, indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ) ∈
      timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t) := fun l =>
    Noise.indicatorConstLp_mem_timeBandL2 _ (hR l) (hRf l) fun q hq =>
      ⟨EReal.coe_le_coe_iff.2 (hRt l q hq), le_top⟩
  have horth : Pairwise fun l l' => inner ℝ (indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ))
      (indicatorConstLp 2 (hR l') (hRf l') (1 : ℝ)) = 0 := by
    intro l l' hll'
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hR l) (hR l') (hRf l) (hRf l'),
      Set.disjoint_iff_inter_eq_empty.1 (hRd hll'), measureReal_def, measure_empty,
      ENNReal.toReal_zero]
  have hnorm : ∀ l, ‖indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ)‖ ^ 2 =
      ((volume : Measure (ℝ × ℝ)) (R l)).toReal := by
    intro l
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      measureReal_def, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have h11 := lintegral_enorm_sum_mul_rpow_eq_of_indep P W hW (hG.1 t ht) t (hG.2.2.2 t ht) L c
    hc (fun l => indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ)) hf horth p
  simp_rw [hnorm] at h11
  have hcm : ∀ l, Measurable (c l) := fun l => (hc l).mono (hG.1 t ht) le_rfl
  have hD : AEStronglyMeasurable
      (fun ω => ∑ l, c l ω * W (indicatorConstLp 2 (hR l) (hRf l) (1 : ℝ)) ω) P :=
    (Finset.measurable_sum _ fun l _ => (hcm l).mul (hW.1 _)).aestronglyMeasurable
  have hg : AEStronglyMeasurable
      (fun ω => ∑ l, c l ω ^ 2 * ((volume : Measure (ℝ × ℝ)) (R l)).toReal) P :=
    (Finset.measurable_sum _ fun l _ => ((hcm l).pow_const 2).mul_const _).aestronglyMeasurable
  rw [eLpNorm_sq_eq_of_lintegral_eq P p hp _ _ hD hg
    (fun ω => Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) h11]
  gcongr
  refine (eLpNorm_sum_sq_mul_le P p hp L c (fun l => (hcm l).aestronglyMeasurable) _
    fun _ => ENNReal.toReal_nonneg).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_toReal (hRf l)]

/-- One time step is a martingale difference: `𝔼[∑_l c_l W(f_l) | G_t] = 0` for `G_t`-measurable
`c_l ∈ L²` and `f_l ∈ L_{t,∞}`. -/
private lemma condExp_sum_mul_noise_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (t : ℝ) (ht : s ≤ t) (L : ℕ) (c : Fin L → Ω → ℝ)
    (hc : ∀ l, Measurable[G t ht] (c l)) (hc2 : ∀ l, MemLp (c l) 2 P)
    (f : Fin L → Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hf : ∀ l, f l ∈ timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) :
    P[fun ω => ∑ l, c l ω * W (f l) ω | G t ht] =ᵐ[P] 0 := by
  have hW2 : ∀ l, MemLp (W (f l)) 2 P := fun l => (hW.2.1.hasGaussianLaw_eval (f l)).memLp_two
  have hint : ∀ l, Integrable (fun ω => c l ω * W (f l) ω) P :=
    fun l => (hc2 l).integrable_mul (hW2 l)
  have hfun : (fun ω => ∑ l, c l ω * W (f l) ω) = ∑ l, fun ω => c l ω * W (f l) ω := by
    funext ω
    simp [Finset.sum_apply]
  have hindW : ∀ l, P[W (f l) | G t ht] =ᵐ[P] fun _ => (0 : ℝ) := by
    intro l
    have h := condExp_indep_eq (noiseSigma_le P W hW.1 _ _ (EReal.coe_lt_top t)) (hG.1 t ht)
      (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ (f l) (hf l)).stronglyMeasurable
      (hG.2.2.2 t ht).symm
    rw [(hW.2.2.1 (f l)).2] at h
    exact h
  have hpull : ∀ l, P[fun ω => c l ω * W (f l) ω | G t ht] =ᵐ[P] 0 := by
    intro l
    show P[c l * W (f l) | G t ht] =ᵐ[P] 0
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hc l).stronglyMeasurable (hint l)
      (hW.2.2.1 (f l)).1, hindW l] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, mul_zero, Pi.zero_apply]
  rw [hfun]
  filter_upwards [condExp_finsetSum (fun l _ => hint l) (G t ht), ae_all_iff.2 hpull]
    with ω h1 h2
  rw [h1, Finset.sum_apply]
  simp [h2]

/-- W14: for a white noise `W`, a filtration `G` compatible with `W` from `s`, a Walsh integral
`J`, a real `p ≥ 2`, and a finite sum `X` of elementary integrands with coefficients in
`L^p(ℙ)`, `‖J(X)‖²_{L^p} ≤ (p - 1) ‖N(0,1)‖²_{L^p} ‖X‖²_{M,p}` (`sec:setting`). -/
theorem eLpNorm_walshIntegral_sq_le_of_mem_span {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s G J) (p : ℝ) (hp : 2 ≤ p) (X : walshDomain P s G)
    (hX : (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ∈
      Submodule.span ℝ (walshElementaryIntegrands P s G (ENNReal.ofReal p))) :
    eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        walshMNormSq P (ENNReal.ofReal p) X := by
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hp
  -- The grid form of `X` (W12b), its integral and its norm (W13).
  obtain ⟨N, τ, hτ, L, A, c, hτm, hAm, hAf, hAd, hcG, hcp, hXg⟩ :=
    exists_grid_form_of_mem_span P s G hG.2.1 (ENNReal.ofReal p)
      (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) hX
  have hR : ∀ (j : Fin N) (l : Fin L),
      MeasurableSet (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) :=
    fun j l => measurableSet_Ioc.prod (hAm l)
  have hRf : ∀ (j : Fin N) (l : Fin L),
      (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) ≠ ∞ :=
    fun j l => volume_Ioc_prod_ne_top _ _ (hAf l)
  have hc2 : ∀ j l, MemLp (c j l) 2 P := fun j l => (hcp j l).mono_exponent hq2
  have hJX := walshIntegral_ae_eq_sum_of_ae_eq_grid P W s G J hJ X N τ hτ hτm L A hR hRf c
    hcG hc2 hXg
  have hM := walshMNormSq_eq_sum_of_ae_eq_grid P (ENNReal.ofReal p)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) N τ hτm L A hAd hR c hXg
  -- The time steps `D_j = ∑_l c_{j,l} W(1_{(τ_j, τ_{j+1}] × A_l})` and their moments (W11).
  let D : Fin N → Ω → ℝ := fun j ω =>
    ∑ l, c j l ω * W (indicatorConstLp 2 (hR j l) (hRf j l) (1 : ℝ)) ω
  have hcelld : ∀ j : Fin N,
      Pairwise (Function.onFun Disjoint fun l => Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) :=
    fun _ _ _ hll' => Set.disjoint_prod.2 (Or.inr (hAd hll'))
  have hstep : ∀ j : Fin N, eLpNorm (D j) (ENNReal.ofReal p) P ^ 2 ≤
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        ∑ l, eLpNorm (c j l) (ENNReal.ofReal p) P ^ 2 *
          (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) := fun j =>
    eLpNorm_sum_mul_noise_sq_le P W hW s G hG p hp (τ j.castSucc) (hτ j.castSucc) L (c j)
      (hcG j) (fun l => Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) (hR j) (hRf j) (hcelld j)
      fun _ _ hq => hq.1.1.le
  have hγ : eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) < ∞ :=
    (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top).eLpNorm_lt_top
  have hDL : ∀ j : Fin N, MemLp (D j) (ENNReal.ofReal p) P := by
    intro j
    have hfin : eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        ∑ l, eLpNorm (c j l) (ENNReal.ofReal p) P ^ 2 *
          (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) < ∞ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top hγ) (ENNReal.sum_lt_top.2 fun l _ =>
        ENNReal.mul_lt_top (ENNReal.pow_lt_top (hcp j l).eLpNorm_lt_top) (hRf j l).lt_top)
    exact (ENNReal.pow_lt_top_iff.1 ((hstep j).trans_lt hfin)).resolve_right two_ne_zero
  -- The martingale-difference inequality (W9) along the grid.
  let idx : ℕ → Fin (N + 1) := fun k => ⟨min k N, Nat.lt_succ_of_le (min_le_right k N)⟩
  let m : ℕ → MeasurableSpace Ω := fun k => G (τ (idx k)) (hτ (idx k))
  let d : ℕ → Ω → ℝ := fun k => if h : k < N then D ⟨k, h⟩ else 0
  have hidx : ∀ (k : ℕ) (h : k < N), idx k = (⟨k, h⟩ : Fin N).castSucc := fun k h =>
    Fin.ext (by simp [idx, h.le])
  have hidx' : ∀ (k : ℕ) (h : k < N), idx (k + 1) = (⟨k, h⟩ : Fin N).succ := fun k h =>
    Fin.ext (by simp [idx]; omega)
  have hd_lt : ∀ (k : ℕ) (h : k < N), d k = D ⟨k, h⟩ := fun k h => by simp [d, h]
  have hd_ge : ∀ k, ¬ k < N → d k = 0 := fun k h => by simp [d, h]
  have hmono : Monotone m := fun k k' hkk' =>
    hG.2.1 _ _ (hτ (idx k)) (hτm.monotone (Fin.mk_le_mk.2 (min_le_min_right N hkk')))
  have hdm : ∀ k, StronglyMeasurable[m (k + 1)] (d k) := by
    intro k
    by_cases h : k < N
    · rw [hd_lt k h]
      show StronglyMeasurable[G (τ (idx (k + 1))) (hτ (idx (k + 1)))] (D ⟨k, h⟩)
      rw [hidx' k h]
      have hst : s < τ (⟨k, h⟩ : Fin N).succ := (hτ _).trans_lt (hτm Fin.castSucc_lt_succ)
      refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun l _ => ?_)
      refine ((hcG ⟨k, h⟩ l).mono (hG.2.1 _ _ _ (hτm.monotone (Fin.castSucc_le_succ _)))
        le_rfl).mul ?_
      exact (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ (EReal.coe_lt_coe_iff.2 hst) _
        (Noise.indicatorConstLp_mem_timeBandL2 _ (hR _ l) (hRf _ l) fun q hq =>
          ⟨EReal.coe_le_coe_iff.2 ((hτ _).trans hq.1.1.le), EReal.coe_le_coe_iff.2 hq.1.2⟩)).mono
        (hG.2.2.1 _ hst) le_rfl
    · rw [hd_ge k h]
      exact stronglyMeasurable_const
  have hdL : ∀ k, MemLp (d k) (ENNReal.ofReal p) P := by
    intro k
    by_cases h : k < N
    · rw [hd_lt k h]
      exact hDL _
    · rw [hd_ge k h]
      exact MemLp.zero
  have hd : ∀ k, P[d k | m k] =ᵐ[P] 0 := by
    intro k
    by_cases h : k < N
    · rw [hd_lt k h]
      show P[D ⟨k, h⟩ | G (τ (idx k)) (hτ (idx k))] =ᵐ[P] 0
      rw [hidx k h]
      exact condExp_sum_mul_noise_eq_zero P W hW s G hG _ _ L (c ⟨k, h⟩) (hcG ⟨k, h⟩)
        (hc2 ⟨k, h⟩) (fun l => indicatorConstLp 2 (hR _ l) (hRf _ l) (1 : ℝ)) fun l =>
          Noise.indicatorConstLp_mem_timeBandL2 _ (hR _ l) (hRf _ l) fun q hq =>
            ⟨EReal.coe_le_coe_iff.2 hq.1.1.le, le_top⟩
    · rw [hd_ge k h, condExp_zero]
  have hW9 := eLpNorm_sum_sq_le_of_condExp_eq_zero P m (fun _ => hG.1 _ _) hmono p hp d hdm hdL
    hd N
  -- Assembly.
  have hsumD : ∀ ω, ∑ j : Fin N, D j ω = ∑ k ∈ Finset.range N, d k ω := by
    intro ω
    rw [← Fin.sum_univ_eq_sum_range (fun k => d k ω) N]
    exact Finset.sum_congr rfl fun j _ => by rw [hd_lt j j.isLt]
  have hJX' : (J X : Ω → ℝ) =ᵐ[P] fun ω => ∑ k ∈ Finset.range N, d k ω := by
    filter_upwards [hJX] with ω hω
    rw [hω, ← hsumD]
  have hsumE : ∑ k ∈ Finset.range N, eLpNorm (d k) (ENNReal.ofReal p) P ^ 2 =
      ∑ j : Fin N, eLpNorm (D j) (ENNReal.ofReal p) P ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => eLpNorm (d k) (ENNReal.ofReal p) P ^ 2) N]
    exact Finset.sum_congr rfl fun j _ => by rw [hd_lt j j.isLt]
  rw [eLpNorm_congr_ae hJX', hM]
  calc _ ≤ ENNReal.ofReal (p - 1) *
        ∑ k ∈ Finset.range N, eLpNorm (d k) (ENNReal.ofReal p) P ^ 2 := hW9
    _ = ENNReal.ofReal (p - 1) * ∑ j : Fin N, eLpNorm (D j) (ENNReal.ofReal p) P ^ 2 := by
      rw [hsumE]
    _ ≤ ENNReal.ofReal (p - 1) * ∑ j : Fin N,
        eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
          ∑ l, eLpNorm (c j l) (ENNReal.ofReal p) P ^ 2 *
            (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) := by
      gcongr with j
      exact hstep j
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end GreensCDRP

end
