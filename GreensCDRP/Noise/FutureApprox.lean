module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Noise.Isonormal
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strict-future approximation of white noise

Truncations above times decreasing to `t` converge in L²; the closed space of
measurable representatives and absorption of null sets give the claimed inclusion.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter Topology

/-- The truncations `f 1_{(t + 1/(n+1), ∞) × ℝ}` of `f ∈ L_{t,∞}` converge to `f` in `L²`. -/
private theorem tendsto_truncation (t : ℝ) (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hf : f ∈ timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t))
    (F : ℕ → Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hF : ∀ n : ℕ, (F n : ℝ × ℝ → ℝ) =ᵐ[volume]
      {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}.indicator (f : ℝ × ℝ → ℝ)) :
    Tendsto F atTop (𝓝 f) := by
  have hS : ∀ n : ℕ, MeasurableSet {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1} :=
    fun n => measurableSet_lt measurable_const measurable_fst
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- `F n - f = -(f 1_{p.1 ≤ t + 1/(n+1)})` almost everywhere.
  have heq : ∀ n : ℕ, eLpNorm (⇑(F n) - ⇑f) 2 volume =
      eLpNorm ({p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}ᶜ.indicator (f : ℝ × ℝ → ℝ)) 2
        volume := by
    intro n
    rw [← eLpNorm_neg]
    apply eLpNorm_congr_ae
    filter_upwards [hF n] with p hp
    have h := Set.indicator_self_add_compl_apply {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}
      (f : ℝ × ℝ → ℝ) p
    rw [Pi.neg_apply, Pi.sub_apply, hp]
    linarith
  refine (tendsto_congr heq).2 ?_
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      ({p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}ᶜ.indicator (f : ℝ × ℝ → ℝ)) volume :=
    fun n => (Lp.aestronglyMeasurable f).indicator (hS n).compl
  have hrw : ∀ n : ℕ,
      eLpNorm ({p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}ᶜ.indicator (f : ℝ × ℝ → ℝ)) 2 volume =
        (∫⁻ x, ‖{p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}ᶜ.indicator (f : ℝ × ℝ → ℝ) x‖ₑ ^
          (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    fun n => eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hmeas n)
  refine (tendsto_congr hrw).2 ?_
  -- Dominated convergence for the integrals, then continuity of `y ↦ y ^ (1/2)` at `0`.
  have hnull : (volume : Measure (ℝ × ℝ)) ({t} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ ({t} ×ˢ Set.univ : Set (ℝ × ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have hb : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [timeBandL2, Set.mem_ofPred_eq] at hf
  have hlim : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), Tendsto (fun n : ℕ =>
      ‖{p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}ᶜ.indicator (f : ℝ × ℝ → ℝ) x‖ₑ ^
        (2 : ENNReal).toReal) atTop (𝓝 0) := by
    filter_upwards [hf, hne] with x hfx hx
    have hxt : x.1 ≠ t := fun h => hx ⟨h, Set.mem_univ _⟩
    rcases lt_or_gt_of_ne hxt with h | h
    · have hf0 : (f : ℝ × ℝ → ℝ) x = 0 :=
        hfx fun hmem => absurd (EReal.coe_le_coe_iff.1 hmem.1) (not_le.2 h)
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Set.indicator_apply_eq_zero.2 fun _ => hf0, enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb.eventually (gt_mem_nhds h)] with n hn
      rw [Set.indicator_of_notMem
          (fun hc => (hc : x ∉ {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}) hn),
        enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  have hint := tendsto_lintegral_of_dominated_convergence'
    (fun x => ‖(f : ℝ × ℝ → ℝ) x‖ₑ ^ (2 : ENNReal).toReal)
    (fun n => (hmeas n).enorm.pow_const _)
    (fun n => Eventually.of_forall fun x =>
      ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self _ _) ENNReal.toReal_nonneg)
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (Lp.eLpNorm_lt_top f)).ne hlim
  rw [lintegral_zero] at hint
  have hc : Tendsto (fun y : ENNReal => y ^ (1 / (2 : ENNReal).toReal)) (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / (2 : ENNReal).toReal)).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  exact hc.comp hint

theorem noiseSigma_le_iSup_noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (t : ℝ) :
    noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t) ≤
      ⨆ n : ℕ, noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
        (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) := by
  obtain ⟨Φ, -, -, hΦ⟩ := exists_isonormal_linearIsometry P W hW
  have hM := iSup_le fun n : ℕ =>
    noiseSigma_le P W hW.1 ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
      (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1)))
  have hle : ∀ n : ℕ, noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
      (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) ≤
      ⨆ n : ℕ, noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
        (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) :=
    fun n => le_iSup (fun n : ℕ => noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
      (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1)))) n
  have hNM := (nullSigmaAlgebra_le_noiseSigma P W
    ((t + 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) : EReal) ⊤
    (EReal.coe_lt_top (t + 1 / (((0 : ℕ) : ℝ) + 1)))).trans (hle 0)
  refine sup_le (iSup₂_le fun f hf => ?_) hNM
  rw [← measurable_iff_comap_le]
  -- The truncations of `f` and their noise values.
  have hex : ∀ n : ℕ, ∃ g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1}.indicator (f : ℝ × ℝ → ℝ) := by
    intro n
    have hm := (Lp.memLp f).indicator
      (measurableSet_lt measurable_const measurable_fst :
        MeasurableSet {p : ℝ × ℝ | t + 1 / ((n : ℝ) + 1) < p.1})
    exact ⟨hm.toLp _, hm.coeFn_toLp⟩
  choose F hF using hex
  have hFband : ∀ n : ℕ, F n ∈ timeBandL2 ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
      (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) := by
    intro n
    simp only [timeBandL2, Set.mem_ofPred_eq]
    filter_upwards [hF n] with p hp hout
    rw [hp]
    refine Set.indicator_of_notMem (fun hps => hout ⟨?_, le_top⟩) _
    exact EReal.coe_le_coe_iff.2 (le_of_lt hps)
  have hmem : ∀ n : ℕ, AEStronglyMeasurable[⨆ n : ℕ,
      noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
        (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1)))] (Φ (F n) : Ω → ℝ) P :=
    fun n => ⟨W (F n), ((measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ (F n)
      (hFband n)).mono (hle n) le_rfl).stronglyMeasurable, hΦ (F n)⟩
  have hlim := (isClosed_aestronglyMeasurable hM).mem_of_tendsto
    ((Φ.continuous.tendsto f).comp (tendsto_truncation t f hf F hF))
    (Eventually.of_forall hmem)
  obtain ⟨g, hg, hfg⟩ := hlim
  exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hNM hg.measurable (hW.1 f)
    ((hΦ f).symm.trans hfg)

end GreensCDRP

end
