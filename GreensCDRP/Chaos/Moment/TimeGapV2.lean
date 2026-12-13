module

public import GreensCDRP.Chaos.Moment.TimeAux
import GreensCDRP.Analysis.MomentMildApproximation
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.Computations.Provider.BridgeIncrement
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# CDRP time moments with the unit gap

The printed stochastic-integral proof of arXiv:2208.11255v3, lem:thmoment, with the
β-dependent envelope and gap range 0 < δ ≤ 1 approved in amended E12.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP.Chaos

universe u

open Moment TimeMoment

/-- The CDRP time-increment moment estimates of lem:thmoment, with the
β-dependent moment envelope and the endpoint δ = 1 (amended E12). -/
theorem chaos_time_increment_moment_le_gap_le_one :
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
        ∀ T K : ℝ, 1 ≤ T → 1 ≤ K → ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ t x : ℝ,
        t ∈ Set.Icc 0 T → t + h ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
        let D := ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T),
          ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V r 0 ω| ^ p) ∂P
        ((∫⁻ ω, ENNReal.ofReal |V (t + h) x ω - V t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * |β| ^ p * T ^ (3 * p / 4) * K ^ p * h ^ (p / 14)) * D) ∧
        (∀ δ ∈ Set.Ioc (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
          (∫⁻ ω, ENNReal.ofReal |V (t + h) x ω - V t x ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * δ ^ (-3 * p / 2) * T ^ (3 * p / 4) *
              K ^ p * h ^ (p / 4)) * D) := by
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
  refine ⟨(cW.toReal * 200) ^ (p / 2) + 1, by positivity, ?_⟩
  intro Ω _ P W hW I hI β V hV T K hT hK h hh t x ht hth hx D
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  have hDdef : D = ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T),
      ∫⁻ ω, ENNReal.ofReal |1 + V r 0 ω| ^ p ∂P := by
    simp only [D, hpne, hpnlt, false_and, ite_false]
  clear_value D
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hh0 : 0 < h := hh.1
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  -- Moments at every positive time up to `T`, through the root law.
  have hroot : ∀ r z : ℝ, 0 < r → r ≤ T →
      eLpNorm (fun ω => 1 + V r z ω) (ENNReal.ofReal p) P ^ p ≤ D := by
    intro r z hr hrT
    rw [(normalized_chaos_root_identDistrib P W I 0 0 r z β (V r z) (V r 0) hW
      (fun k _ => hI k) hr (by simpa only [sub_zero] using hV r z hr.le)
      (by simpa only [sub_zero] using hV r 0 hr.le)).eLpNorm_eq,
      ← lintegral_ofReal_abs_rpow_eq_eLpNorm P ((Lp.aestronglyMeasurable (V r 0)).const_add 1) hp0,
      hDdef]
    exact le_iSup₂_of_le r ⟨hr.le, hrT⟩ le_rfl
  -- The Walsh setup started at time `0`.
  have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0
  obtain ⟨J, hJ, -⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW 0
    (noiseFiltration P W 0) hG
  have hV' : ∀ r z, 0 < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r z q / heat (r - 0) (z - 0)) (V r z) := by
    intro r z hr
    simpa only [sub_zero] using hV r z hr.le
  have hth0 : 0 < t + h := by linarith [ht.1]
  obtain ⟨X₁, hX₁, hJ₁, A₁, hA₁, hA₁c⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0
      (noiseFiltration P W 0) hG J hJ I hI p 0 β hp.le V hV' (t + h) x hth0
  rcases ht.1.lt_or_eq with htpos | ht0
  · ------------------------------------------------------------------
    -- Positive starting time.
    obtain ⟨X₂, hX₂, hJ₂, A₂, hA₂, hA₂c⟩ :=
      exists_normalized_mild_integrand_elementary_approximation P W hW 0
        (noiseFiltration P W 0) hG J hJ I hI p 0 β hp.le V hV' t x htpos
    have hAconv : Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
        ((A₁ n - A₂ n) - ((X₁ - X₂ : walshDomain P 0 (noiseFiltration P W 0)) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))) Filter.atTop (nhds 0) := by
      rw [← tendsto_rpow_half_zero_iff]
      have h1 := tendsto_rpow_half_zero_iff.mpr hA₁c
      have h2 := tendsto_rpow_half_zero_iff.mpr hA₂c
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) (fun n => ?_)
      have hdec : (A₁ n - A₂ n) - ((X₁ - X₂ : walshDomain P 0 (noiseFiltration P W 0)) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
          (A₁ n - (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) +
            -(A₂ n - (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) := by
        rw [Submodule.coe_sub]
        abel
      rw [hdec]
      refine (walshMNormSq_add_rpow_le P p (by linarith) _ _).trans ?_
      rw [walshMNormSq_neg]
    -- The two terms in `lem:thmoment`: old noise and newly added noise.
    let oldIntervalKernel : ℝ × ℝ → ℝ := fun q =>
      (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x -
          heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x)
    let newNoiseKernel : ℝ × ℝ → ℝ := fun q =>
      (Set.Ioo t (t + h)).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x)
    let incrementKernel : ℝ × ℝ → ℝ := fun q => oldIntervalKernel q + newNoiseKernel q
    have hsec := ae_section_increment P V htpos hh0 x _ _ hX₁ hX₂
    have hmc : Measurable incrementKernel :=
      (((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
        ((measurable_bridge (t + h) x).sub (measurable_bridge t x))).add
      (((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
        (measurable_bridge (t + h) x))
    have hD : ∀ q : ℝ × ℝ,
        incrementKernel q ≠ 0 →
        eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ p ≤ D := by
      intro q hq
      have hmem : q.1 ∈ Set.Ioo 0 (t + h) := by
        by_contra hn
        have n1 : q.1 ∉ Set.Ioo 0 t := fun hm => hn ⟨hm.1, by linarith [hm.2]⟩
        have n2 : q.1 ∉ Set.Ioo t (t + h) := fun hm => hn ⟨htpos.trans hm.1, hm.2⟩
        exact hq (by simp only [incrementKernel, oldIntervalKernel, newNoiseKernel,
          Set.indicator_of_notMem n1, Set.indicator_of_notMem n2,
          zero_mul, add_zero])
      exact hroot q.1 q.2 hmem.1 (hmem.2.le.trans hth.2)
    have hkey := fun B hB => moment_le_of_kernel P W hW (noiseFiltration P W 0) hG J hJ p hp.le
      V D (X₁ - X₂) (fun n => A₁ n - A₂ n) (fun n => Submodule.sub_mem _ (hA₁ n) (hA₂ n))
      hAconv _ hmc hsec hD B hB
    rw [← hcW] at hkey
    have hΔJ : V (t + h) x - V t x = β • J (X₁ - X₂) := by
      rw [← hJ₁, ← hJ₂, ← smul_sub, map_sub]
    have h2T : (1 : ℝ) < 2 * T := by linarith
    have h2K : (1 : ℝ) < 2 * K := by linarith
    have hx2K : x ∈ Set.Icc (-(2 * K)) (2 * K) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ht2T : t ≤ 2 * T := by linarith [ht.2]
    obtain ⟨hi1, hi2, hb1, hb2⟩ := Provider.integral_bridge_time_increment_sq_le_Ioc (2 * T) (2 * K) h2T h2K
      t ⟨ht.1, ht2T⟩ x hx2K h ⟨hh0.le, hh.2.le⟩
    have hint := lintegral_increment_kernel_sq htpos hh0 x hi1 hi2
    rw [lintegral_sub_rpow_eq P _ _ _ β hΔJ hp0]
    refine ⟨?_, ?_⟩
    · -- The general bound.
      have hB := hint.trans (ENNReal.ofReal_le_ofReal
        (first_display_bound hT hK hh0 hh.2.le hb1 le_rfl))
      refine (time_increment_moment_coefficient_le hp0 hcWtop β _ (by positivity) D _ (hkey _ hB)).trans
        (le_of_eq ?_)
      rw [rpow_half_first hT0 hK0 hh0.le]
      congr 2
      ring
    · -- The bound away from time zero.
      intro δ hδ htδ hthδ
      have hδ0 : 0 < δ := hδ.1
      have hb2' := hb2 δ hδ ⟨htδ.1, ht2T⟩ ⟨hthδ.1, by linarith [hthδ.2]⟩
      have hB := hint.trans (ENNReal.ofReal_le_ofReal
        (second_display_bound hδ.1 hδ.2 hT hK hh0 hb2' le_rfl))
      refine (time_increment_moment_coefficient_le hp0 hcWtop β _ (by positivity) D _ (hkey _ hB)).trans
        (le_of_eq ?_)
      rw [rpow_half_second hδ.1.le hT0 hK0 hh0.le]
      congr 2
      ring
  · ------------------------------------------------------------------
    -- Starting time zero.
    subst ht0
    have hV0 : V 0 x = 0 :=
      hasChaosSeriesSum_unique P I β _ _ _ (hV 0 x le_rfl)
        (by simpa only [sub_self, sub_zero] using
          hasChaosSeriesSum_normalized_diagonal P I 0 0 x β)
    have hmc : Measurable fun q : ℝ × ℝ =>
        (Set.Ioo 0 (0 + h)).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (0 + h - q.1) (x - q.2) * heat q.1 q.2 / heat (0 + h) x) :=
      ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
        (measurable_bridge (0 + h) x)
    have hsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => ((X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω =>
          (Set.Ioo 0 (0 + h)).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (0 + h - q.1) (x - q.2) * heat q.1 q.2 / heat (0 + h) x) *
              (1 + V q.1 q.2 ω) := by
      filter_upwards [hX₁] with q hq
      filter_upwards [hq] with ω hω
      rw [hω]
      simp only [sub_zero]
    have hD : ∀ q : ℝ × ℝ,
        (Set.Ioo 0 (0 + h)).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (0 + h - q.1) (x - q.2) * heat q.1 q.2 / heat (0 + h) x) ≠ 0 →
        eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ p ≤ D := by
      intro q hq
      have hmem : q.1 ∈ Set.Ioo 0 (0 + h) := by
        by_contra hn
        exact hq (by simp only [Set.indicator_of_notMem hn, zero_mul])
      exact hroot q.1 q.2 hmem.1 (hmem.2.le.trans hth.2)
    have hkey := fun B hB => moment_le_of_kernel P W hW (noiseFiltration P W 0) hG J hJ p hp.le
      V D X₁ A₁ hA₁ hA₁c _ hmc hsec hD B hB
    rw [← hcW] at hkey
    have hΔJ : V (0 + h) x - V 0 x = β • J X₁ := by
      rw [hV0, sub_zero, hJ₁]
    rw [lintegral_sub_rpow_eq P _ _ _ β hΔJ hp0]
    refine ⟨?_, ?_⟩
    · have hB : ∫⁻ q, ENNReal.ofReal (((Set.Ioo 0 (0 + h)).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (0 + h - q.1) (x - q.2) * heat q.1 q.2 / heat (0 + h) x)) ^ 2)
            ∂(volume : Measure (ℝ × ℝ)) ≤
          ENNReal.ofReal (200 * (T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ))) := by
        rw [lintegral_bridge_kernel_sq hth0 x, zero_add]
        exact ENNReal.ofReal_le_ofReal (zero_start_bound hT hK hh0 hh.2.le)
      refine (time_increment_moment_coefficient_le hp0 hcWtop β _ (by positivity) D _ (hkey _ hB)).trans
        (le_of_eq ?_)
      rw [rpow_half_first hT0 hK0 hh0.le]
      congr 2
      ring
    · intro δ hδ htδ
      exact absurd htδ.1 (not_le.mpr hδ.1)
end GreensCDRP.Chaos

end
