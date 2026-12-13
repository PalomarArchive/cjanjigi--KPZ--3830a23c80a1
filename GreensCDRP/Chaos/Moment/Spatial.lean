module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
public import GreensCDRP.Chaos.Moment.KernelMoment
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Analysis.MomentMildApproximation
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.Computations.Provider.BridgeIncrementSpace
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# CDRP spatial increment moments

The stochastic-integral proof of `lem:xymoment`, using the root law and
the deterministic bridge increment estimate.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP

universe u

/-- The normalized CDRP spatial increment bound of `lem:xymoment`. -/
theorem normalized_chaos_spatial_increment_moment_le :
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
        ∀ t x y : ℝ, 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal |V t y ω - V t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * |β| ^ p * |x - y| ^ (p / 2)) *
            (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
              ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V r 0 ω| ^ p) ∂P) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨cW, hcW⟩ : ∃ c : ℝ≥0∞, c = ENNReal.ofReal (p - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (ProbabilityTheory.gaussianReal 0 1) ^ 2 :=
    ⟨_, rfl⟩
  have hcWtop : cW ≠ ∞ := by
    rw [hcW]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top
      (ProbabilityTheory.memLp_id_gaussianReal' (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)
  refine ⟨cW.toReal ^ (p / 2) + 1, by positivity, ?_⟩
  intro Ω _ P W hW I hI β V hV t x y ht
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  simp only [hpne, hpnlt, false_and, ite_false]
  set D : ℝ≥0∞ := ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
    ∫⁻ ω, ENNReal.ofReal |1 + V r 0 ω| ^ p ∂P with hD
  rcases ht.lt_or_eq with htpos | rfl
  swap
  · -- Zero duration: both normalized sums vanish.
    have h0 : ∀ z, V 0 z = 0 := fun z =>
      hasChaosSeriesSum_unique P I β _ _ _ (hV 0 z le_rfl)
        (by simpa only [sub_self, sub_zero] using
          hasChaosSeriesSum_normalized_diagonal P I 0 0 z β)
    have hz : (∫⁻ ω, ENNReal.ofReal |V 0 y ω - V 0 x ω| ^ p ∂P) = 0 := by
      rw [h0 y, h0 x]
      simp only [sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0,
        lintegral_zero]
    rw [hz]
    exact zero_le
  -- The Walsh setup started at time `0`.
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0
  obtain ⟨J, hJ, -⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW 0
    (noiseFiltration P W 0) hG
  have hV' : ∀ r z, 0 < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r z q / heat (r - 0) (z - 0)) (V r z) := by
    intro r z hr
    simpa only [sub_zero] using hV r z hr.le
  obtain ⟨Xy, hXy, hJy, Ay, hAy, hAyc⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0
      (noiseFiltration P W 0) hG J hJ I hI p 0 β hp.le V hV' t y htpos
  obtain ⟨Xx, hXx, hJx, Ax, hAx, hAxc⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0
      (noiseFiltration P W 0) hG J hJ I hI p 0 β hp.le V hV' t x htpos
  set Δ : walshDomain P 0 (noiseFiltration P W 0) := Xy - Xx with hΔ
  have hΔsub : (Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
      (Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) -
        (Xx : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := rfl
  -- Elementary approximants of the difference.
  have hAconv : Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
      ((Ay n - Ax n) - (Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
      Filter.atTop (nhds 0) := by
    rw [← tendsto_rpow_half_zero_iff]
    have hy := tendsto_rpow_half_zero_iff.mpr hAyc
    have hx := tendsto_rpow_half_zero_iff.mpr hAxc
    have hsum := hy.add hx
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) (fun n => ?_)
    have hdec : (Ay n - Ax n) - (Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
        (Ay n - (Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) +
          -(Ax n - (Xx : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) := by
      rw [hΔsub]
      abel
    rw [hdec]
    refine (walshMNormSq_add_rpow_le P p (by linarith) _ _).trans ?_
    rw [walshMNormSq_neg]
  -- The kernel of the difference.
  set c : ℝ × ℝ → ℝ := fun q => (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
    (heat (t - q.1) (y - q.2) * heat q.1 q.2 / heat t y -
      heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x) with hc
  have hheat : ∀ f g : ℝ × ℝ → ℝ, Measurable f → Measurable g →
      Measurable fun q => heat (f q) (g q) :=
    fun f g hf hg => measurable_heat.comp (hf.prodMk hg)
  have hmc : Measurable c := by
    refine Measurable.mul ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst) ?_
    refine Measurable.sub ?_ ?_
    · exact ((hheat _ _ (by fun_prop) (by fun_prop)).mul
        (hheat _ _ (by fun_prop) (by fun_prop))).div_const _
    · exact ((hheat _ _ (by fun_prop) (by fun_prop)).mul
        (hheat _ _ (by fun_prop) (by fun_prop))).div_const _
  -- The elementary approximation and the section identity keep the same integrand.
  have hsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω => c q * (1 + V q.1 q.2 ω) := by
    have hsub := Lp.coeFn_sub
      (Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
      (Xx : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := P)).quasiMeasurePreserving.ae hsub
    have hsections := Measure.ae_ae_of_ae_prod hswap
    filter_upwards [hsections, hXy, hXx] with q hq hqy hqx
    filter_upwards [hq, hqy, hqx] with ω hω hωy hωx
    simp only [Prod.swap_prod_mk, Pi.sub_apply] at hω
    rw [hΔsub, hω, hωy, hωx]
    simp only [hc, sub_zero]
    ring
  -- The root law bounds every active section by the same envelope.
  have hD : ∀ q : ℝ × ℝ, c q ≠ 0 →
      eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ p ≤ D := by
    intro q hq
    have hmem : q.1 ∈ Set.Ioo 0 t := by
      by_contra hn
      exact hq (by simp only [hc, Set.indicator_of_notMem hn, zero_mul])
    have hlaw := normalized_chaos_root_identDistrib P W I 0 0 q.1 q.2 β
      (V q.1 q.2) (V q.1 0) hW (fun k _ => hI k) hmem.1
      (by simpa only [sub_zero] using hV q.1 q.2 hmem.1.le)
      (by simpa only [sub_zero] using hV q.1 0 hmem.1.le)
    rw [hlaw.eLpNorm_eq, ← lintegral_ofReal_abs_rpow_eq_eLpNorm P
      ((Lp.aestronglyMeasurable (V q.1 0)).const_add 1) hp0]
    exact le_iSup₂_of_le q.1 ⟨hmem.1.le, hmem.2.le⟩ le_rfl
  -- The deterministic kernel integral.
  have hint : ∫⁻ q, ENNReal.ofReal (c q ^ 2) ∂(volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal |x - y| := by
    obtain ⟨hi1, hi2, hi3⟩ := GreensCDRP.Provider.integral_bridge_space_increment_sq_le t htpos x y
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmc.pow_const 2).ennreal_ofReal.aemeasurable]
    have hslice : ∀ r : ℝ, ∫⁻ z, ENNReal.ofReal (c (r, z) ^ 2) =
        (Set.Ioo 0 t).indicator (fun r => ENNReal.ofReal (∫ z : ℝ,
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) r := by
      intro r
      by_cases hr : r ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem hr, ofReal_integral_eq_lintegral_ofReal (hi1 r hr)
          (Filter.Eventually.of_forall fun z => sq_nonneg _)]
        refine lintegral_congr fun z => ?_
        simp only [hc, Set.indicator_of_mem hr, one_mul]
      · rw [Set.indicator_of_notMem hr]
        simp only [hc, Set.indicator_of_notMem hr, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun r => integral_nonneg fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hi3
  -- BDG, the section envelope, and the deterministic energy are shared with time moments.
  have hJp := Chaos.Moment.moment_le_of_kernel P W hW (noiseFiltration P W 0) hG J hJ
    p hp.le V D Δ (fun n => Ay n - Ax n)
    (fun n => Submodule.sub_mem _ (hAy n) (hAx n)) hAconv c hmc hsec hD _ hint
  rw [← hcW, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)] at hJp
  have hdiff : V t y - V t x = β • J Δ := by
    rw [← hJy, ← hJx, ← smul_sub, hΔ, map_sub]
  rw [Chaos.Moment.lintegral_sub_rpow_eq P _ _ _ β hdiff hp0]
  calc ‖β‖ₑ ^ p * eLpNorm (J Δ : Ω → ℝ) (ENNReal.ofReal p) P ^ p
      ≤ ‖β‖ₑ ^ p * (cW ^ (p / 2) * (ENNReal.ofReal (|x - y| ^ (p / 2)) * D)) := by gcongr
    _ = ENNReal.ofReal (cW.toReal ^ (p / 2) * |β| ^ p * |x - y| ^ (p / 2)) * D := by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          ← ENNReal.ofReal_toReal hcWtop,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ ENNReal.ofReal ((cW.toReal ^ (p / 2) + 1) * |β| ^ p * |x - y| ^ (p / 2)) * D := by
        gcongr
        linarith

end GreensCDRP

end
