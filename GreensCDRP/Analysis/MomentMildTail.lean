module

public import GreensCDRP.Analysis.MomentMildTailFiniteSum
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Analysis.MomentChaosTail
public import GreensCDRP.WalshChaos.ChaosMild
public import GreensCDRP.WalshChaos.ChaosSumConventions
public import GreensCDRP.WalshChaos.ChaosSumScaling
public import GreensCDRP.WalshChaos.MultipleIntegralSucc
public import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Run 071 item mom_M2: mild-integrand Lp tail

The normalized mild integrand is constructed from the actual chaos sections.

Origin: Run 071 (drafting), audited in Run 074 (intake audit IMa), with the Summable conjuncts of audit IMa
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

@[expose] public section

namespace GreensCDRP

open MomentMildTail

/-- The complete normalized mild integrand and its finite-chaos mixed-norm tail (`eq:SHEchaos`). -/
theorem exists_normalized_mild_integrand_lp_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ)
    (G : (r : ℝ) → s ≤ r → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k)) (p y β : ℝ) (hp : 2 ≤ p)
    (V : ℝ → ℝ → Lp ℝ 2 P)
    (hV : ∀ r z, s < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y r z q / heat (r - s) (z - y)) (V r z))
    (t x : ℝ) (hst : s < t)
    (T : ℝ) (hT : t - s ≤ T) :
    let a : ℕ → ℝ := fun k => Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))
    let c : ℝ := (p - 1) *
      (eLpNorm (fun z : ℝ => z) (ENNReal.ofReal p) (gaussianReal 0 1)).toReal ^ 2
    let l : ℝ := Real.sqrt c * |β| * T ^ (1 / 4 : ℝ)
    ∃ (X : walshDomain P s G) (Φ : ℕ → walshDomain P s G)
      (g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ k, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun q => rhoK k s y t x q / heat (t - s) (x - y)) ∧
      (∀ j, (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        ∃ Fq : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)),
          ((Fq : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume]
            fun u => g (j + 1) (Fin.snoc (α := fun _ => ℝ × ℝ) u q)) ∧
          ((fun ω => ((Φ j : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
            =ᵐ[P] (I j Fq : Ω → ℝ))) ∧
        J (Φ j) = I (j + 1) (g (j + 1))) ∧
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
          =ᵐ[P] fun ω => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
              heat (t - s) (x - y)) * (1 + V q.1 q.2 ω)) ∧
      β • J X = V t x ∧
      (∫⁻ q : ℝ × ℝ, ENNReal.ofReal
        (((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
            heat (t - s) (x - y))) ^ 2)) =
        ENNReal.ofReal (a 1 * Real.sqrt (t - s)) ∧
      (∀ N : ℕ,
        Summable (fun k : ℕ => Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) ∧
        walshMNormSq P (ENNReal.ofReal p)
          ((X - ∑ j ∈ Finset.range (N + 1), β ^ j • Φ j :
            walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ≤
          ENNReal.ofReal ((∑' k : ℕ,
            Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) ^ 2 *
              a 1 * Real.sqrt (t - s))) ∧
      Tendsto (fun N : ℕ => walshMNormSq P (ENNReal.ofReal p)
        ((X - ∑ j ∈ Finset.range (N + 1), β ^ j • Φ j :
          walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
        atTop (𝓝 0) := by
  intro a c l
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let B : ℝ × ℝ → ℝ := fun q =>
    (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
      (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
        heat (t - s) (x - y))
  obtain ⟨g, hg, _⟩ := normalized_chaos_sum_lp_tail_le P W hW I hI p s y t x β
    (V t x) hp hst (hV t x hst)
  -- Realize each chaos section by a Walsh integrand.
  have hPhi : ∀ j, ∃ Φ : walshDomain P s G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        ∃ Fq : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)),
          ((Fq : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume]
            fun u => g (j + 1) (Fin.snoc (α := fun _ => ℝ × ℝ) u q)) ∧
          ((fun ω => ((Φ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
            =ᵐ[P] (I j Fq : Ω → ℝ))) ∧
      J Φ = I (j + 1) (g (j + 1)) := by
    intro j
    apply exists_walsh_eq_multipleWienerIntegral_succ P W s G hG J hJ j (I j) (hI j)
      (I (j + 1)) (hI (j + 1)) (g (j + 1))
    filter_upwards [hg (j + 1) (by omega)] with q hq hn
    rw [hq, rhoK_succ_eq_zero j s y t x q hn, zero_div]
  choose Φ hΦsec hΦJ using hPhi
  have hsnoc : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ j : ℕ,
      (fun u => g (j + 1) (Fin.snoc (α := fun _ => ℝ × ℝ) u q)) =ᵐ[volume]
        fun u => rhoK (j + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) u q) /
          heat (t - s) (x - y) :=
    ae_all_iff.2 fun j => ae_snoc_section (hg (j + 1) (by omega))
  -- Choose the order-zero class once for all constant sections.
  obtain ⟨one, hone, hI0⟩ := exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
  have hsections : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      ∃ F : (j : ℕ) → Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)),
        (∀ j, (fun ω => ((Φ j : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
          =ᵐ[P] (I j (F j) : Ω → ℝ)) ∧
        (∀ j, (F j : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume] fun u =>
          (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 * heat (t - q.1) (x - q.2) *
            rhoK j s y q.1 q.2 u / heat (t - s) (x - y)) ∧
        I 0 (F 0) = B q • one := by
    filter_upwards [ae_all_iff.2 hΦsec, hsnoc] with q hq hs
    choose F hF hFI using hq
    have hFc : ∀ j, (F j : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume] fun u =>
          (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 * heat (t - q.1) (x - q.2) *
            rhoK j s y q.1 q.2 u / heat (t - s) (x - y) := by
      intro j
      filter_upwards [hF j, hs j] with u h1 h2
      rw [h1, h2]
      have hr := rhoK_succ_snoc j s y t x q.1 q.2 u
      rw [Prod.mk.eta] at hr
      rw [hr, heat_mul_rhoK_eq_indicator]
    refine ⟨F, hFI, hFc, hI0 (F 0) (B q) ?_⟩
    filter_upwards [hFc 0] with u hu
    rw [hu, rhoK_zero_apply]
    dsimp only [B]
    ring
  have hPhi0 : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((Φ 0 : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
        fun _ => B q := by
    filter_upwards [hsections] with q hq
    obtain ⟨F, hFI, _, hF0⟩ := hq
    filter_upwards [hFI 0, Lp.coeFn_smul (B q) one, hone] with ω h1 h2 h3
    rw [h1, hF0, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
  -- Assemble the mild integrand and identify its normalized bridge kernel.
  have hX := normalized_mild_exists P W hW s G hG J hJ I hI y β V hV t x hst (Φ 0) hPhi0
  obtain ⟨X, hXsec, hXJ⟩ := hX
  have hBint : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((B q) ^ 2)) =
      ENNReal.ofReal (a 1 * Real.sqrt (t - s)) := by
    simpa only [a, Nat.cast_one] using bridge_integral s y t x hst
  have hsum : Summable (fun k : ℕ => Real.sqrt (a k) * l ^ k) := by
    simpa only [pow_zero, one_mul] using summable_sqrt_rhoK_norm_coefficient 0 l
  have hshift : ∀ N, Summable (fun k : ℕ => Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) := by
    intro N
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).2 hsum
  let S : ℕ → walshDomain P s G := fun N => ∑ j ∈ Finset.range (N + 1), β ^ j • Φ j
  have hSsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ N,
      (fun ω => ((S N : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
        fun ω => ∑ j ∈ Finset.range (N + 1), β ^ j *
          ((Φ j : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q) := by
    rw [ae_all_iff]
    intro N
    refine ae_section_of_ae_eq P
      (f := fun v => (S N : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) v)
      (g := fun v => ∑ j ∈ Finset.range (N + 1), β ^ j *
        (Φ j : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) v) ?_
    dsimp only [S]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact coeFn_sum_range_smul _ _ _
  have hsubsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ N,
      (fun ω => (((X - S N : walshDomain P s G) :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
          fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q) -
            ((S N : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q) := by
    rw [ae_all_iff]
    intro N
    refine ae_section_of_ae_eq P
      (f := fun v => ((X - S N : walshDomain P s G) :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) v)
      (g := fun v => (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) v -
        (S N : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) v) ?_
    exact Lp.coeFn_sub _ _
  -- Integrate the sectionwise finite-sum tail bound.
  have htail : ∀ N : ℕ,
      walshMNormSq P (ENNReal.ofReal p)
        ((X - S N : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ≤
      ENNReal.ofReal ((∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) ^ 2 *
        a 1 * Real.sqrt (t - s)) := by
    intro N
    let H : ℝ := ∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)
    have hT0 : 0 ≤ T := by linarith
    have hl : 0 ≤ l := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg hT0 _)
    have hH : 0 ≤ H := tsum_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hl _)
    have hpoint : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        eLpNorm (fun ω => (((X - S N : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (|B q| * H) := by
      filter_upwards [hsections, hXsec, hSsec, hsubsec] with q hq hXq hSq hsubq
      obtain ⟨F, hFI, hFc, hF0⟩ := hq
      apply normalized_section_tail P W hW I hI p s y t x β T hp hT q (V q.1 q.2)
        (hV q.1 q.2) one hone F
        (fun j ω => ((Φ j : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
        hFI hFc hF0 N _
      filter_upwards [hsubq N, hXq, hSq N] with ω h1 h2 h3
      rw [h1, h2, h3]
    rw [walshMNormSq_eq]
    calc (∫⁻ q : ℝ × ℝ, eLpNorm (fun ω => (((X - S N : walshDomain P s G) :
            Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) (ENNReal.ofReal p) P ^ 2)
        ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((B q) ^ 2) * ENNReal.ofReal (H ^ 2) := by
          apply lintegral_mono_ae
          filter_upwards [hpoint] with q hq
          calc _ ≤ ENNReal.ofReal (|B q| * H) ^ 2 := pow_le_pow_left' hq 2
            _ = _ := by
              rw [← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) hH), mul_pow, sq_abs,
                ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ENNReal.ofReal ((H ^ 2) * a 1 * Real.sqrt (t - s)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hBint,
            ← ENNReal.ofReal_mul (mul_nonneg (rhoK_norm_coefficient_pos 1).le
              (Real.sqrt_nonneg _))]
          congr 1
          ring
  refine ⟨X, Φ, g, hg, fun j => ⟨hΦsec j, hΦJ j⟩, hXsec, hXJ, hBint,
    fun N => ⟨hshift N, htail N⟩, ?_⟩
  -- Summability sends the finite-chaos tails to zero.
  have hlim : Tendsto (fun N : ℕ => ∑' k : ℕ,
      Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) atTop (𝓝 (0 : ℝ)) := by
    refine ((tendsto_sum_nat_add (fun k : ℕ => Real.sqrt (a k) * l ^ k)).comp
      (tendsto_add_atTop_nat 1)).congr (fun N => ?_)
    simp only [Function.comp_apply, Nat.add_assoc]
  have hreal := (((hlim.pow 2).mul_const (a 1)).mul_const (Real.sqrt (t - s)))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hreal
  have hlim' := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  rw [ENNReal.ofReal_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => zero_le) htail

end GreensCDRP

end
