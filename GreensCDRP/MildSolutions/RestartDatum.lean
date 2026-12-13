module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.MildSolutions.RnVersion
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Chaos.Provider.MomentBound
import GreensCDRP.Chaos.Provider.CovShift
import GreensCDRP.Chaos.Provider.CovShear
import GreensCDRP.WalshChaos.ChaosSumConventions
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.Chaos.Provider.RnFieldAeEq

/-! H23: no BG or measurability assumption is hidden in the datum. -/
@[expose] public section
namespace GreensCDRP
open MeasureTheory
universe u

private theorem heat_le_heat_zero_datum {τ : ℝ} (ξ : ℝ) (hτ : 0 < τ) : heat τ ξ ≤ heat τ 0 := by
  delta heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ), mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  have : 0 ≤ ξ ^ 2 / (2 * τ) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  rw [neg_div]
  linarith

/-- The heat kernel at positive time is a probability density in its space variable. -/
private theorem lintegral_heat_datum {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (heat τ (z - y)) = 1 := by
  have hv : NNReal.mk τ hτ.le ≠ 0 := fun h => hτ.ne' (congrArg NNReal.toReal h)
  simp_rw [heat_eq_centered_gaussianPDFReal hτ, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one y hv

/-- The Green function at the restart time is measurable, positive, and admissible
for the BG construction used in `lem:ChaKol`; its moments follow `lem:mombd`. -/
theorem isRnField_restart_datum
    (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (s r y β : ℝ) (hsr : s < r)
    (f : Ω → C(ℝ, ℝ))
    (hf : ∀ ω z, f ω z = heat (r - s) (z - y) *
      Z ω (⟨(s, y, r, z), hsr.le⟩, β)) :
    Measurable[noiseFiltration P W s r hsr.le] f ∧
    (∀ᵐ ω ∂P, ∀ z : ℝ, 0 ≤ f ω z) ∧
    (∀ᵐ ω ∂P, volume.withDensity (fun z => ENNReal.ofReal (f ω z)) ∈ icm) ∧
    ∀ p : ℝ, 0 < p → ∃ a : ℝ, 0 < a ∧
      (⨆ z : ℝ, ENNReal.ofReal (Real.exp (-(a * |z|))) *
        ∫⁻ ω, ‖f ω z‖ₑ ^ p ∂P) < ⊤ := by
  have hrs : 0 < r - s := sub_pos.2 hsr
  -- Measurability for the past of the noise at `r`, evaluation by evaluation.
  have hmeas : Measurable[noiseFiltration P W s r hsr.le] f := by
    refine (@ContinuousMap.measurable_iff_eval ℝ ℝ _ _ _ _ _ _ _ _ Ω
      (noiseFiltration P W s r hsr.le) f).2 fun z => ?_
    have h := (isRnField_noiseFiltration_version Ω P W hW Z hZ).1 s y r z β hsr.le
    have he : (fun ω => f ω z) = fun ω => heat (r - s) (z - y) *
        Z ω (⟨(s, y, r, z), hsr.le⟩, β) := funext fun ω => hf ω z
    rw [he]
    exact h.const_mul _
  -- Positivity, from the regular root and uniqueness of continuous modifications.
  obtain ⟨Z₀, hZ₀, -, ⟨I₀, -, V₀, U₀, -, hev⟩, -⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField Ω P W hW
  have hEq := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise Ω P W hW Z Z₀ hZ hZ₀
  have hfpos : ∀ᵐ ω ∂P, ∀ z : ℝ, 0 < f ω z := by
    filter_upwards [hEq, hev] with ω h1 h3 z
    rw [hf, h1]
    exact mul_pos (HeatKernel.heat_pos hrs _) (h3.2.2.2 s y r z β hsr.le)
  -- Moments from lem:mombd, transported by the shift and shear laws of lem:cov.
  have hmom : ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ,
      ∫⁻ ω, ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (r - s))) := by
    classical
    intro p hp
    obtain ⟨I, hI, hpt⟩ := hZ.2
    have rootExists (b t : ℝ) :
        ∃ V : Lp ℝ 2 P, 0 ≤ t → HasChaosSeriesSum P I b
          (fun k q => rhoK k 0 0 t 0 q / heat t 0) V := by
      by_cases ht : 0 < t
      · obtain ⟨V, hV, _⟩ := (hpt 0 0 t 0 b ht.le).1 ht
        exact ⟨V, fun _ => by simpa only [sub_zero] using hV⟩
      · refine ⟨0, fun h0 => ?_⟩
        have ht' : t = 0 := le_antisymm (le_of_not_gt ht) h0
        subst t
        simpa only [sub_zero] using hasChaosSeriesSum_normalized_diagonal P I 0 0 0 b
    choose root hroot using rootExists
    obtain ⟨C, hC, hb⟩ := GreensCDRP.Provider.chaos_moment_bound.{u} p
    have horigin := (hb Ω P W hW I hI root hroot (r - s) β hrs.le).2.2 hp
    simp only [ite_eq_right hp.ne', ite_eq_right (not_and_of_not_left _ hp.not_gt)] at horigin
    refine ⟨C, hC, fun z => ?_⟩
    obtain ⟨V, hV, hZV⟩ := (hpt s y r z β hsr.le).1 hsr
    obtain ⟨Vm, hVm, _⟩ := (hpt 0 0 (r - s) (z - y) β hrs.le).1 hrs
    have hshift := (GreensCDRP.Provider.chaos_shift_covariance Ω P W I 1
        (fun _ => s) (fun _ => y) (fun _ => r) (fun _ => z) (fun _ => β)
        (-s) (-y) (fun _ => V) (fun _ => Vm) hW (fun k _ => hI k) (fun _ => hsr)
        (fun _ => hV) (fun _ => by
          rw [show s + -s = 0 by ring, show y + -y = 0 by ring, show r + -s = r - s by ring,
            show z + -y = z - y by ring]
          exact hVm)).1.1
    let ν := -(z - y) / (r - s)
    have hz : (z - y) + ν * ((r - s) - 0) = 0 := by
      dsimp [ν]
      rw [sub_zero, div_mul_cancel₀ _ hrs.ne']
      ring
    have hshear := (GreensCDRP.Provider.chaos_shear_covariance Ω P W I 1
        (fun _ => 0) (fun _ => 0) (fun _ => r - s) (fun _ => z - y) (fun _ => β)
        0 ν (fun _ => Vm) (fun _ => root β (r - s)) hW (fun k _ => hI k) (fun _ => hrs)
        (fun _ => hVm) (fun _ => by
          rw [hz, show (0 : ℝ) + ν * (0 - 0) = 0 by ring, sub_zero, sub_zero]
          exact hroot β (r - s) hrs.le)).1.1
    have hdist := (hshift.symm.trans hshear.symm).comp (measurable_pi_apply (0 : Fin 1))
    calc ∫⁻ ω, ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ p ∂P :=
          lintegral_congr_ae (hZV.mono fun ω hω => by
            simp only [hω, Real.enorm_eq_ofReal_abs])
      _ = ∫⁻ ω, ENNReal.ofReal |1 + root β (r - s) ω| ^ p ∂P :=
        (hdist.comp (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal |x| ^ p))).lintegral_eq
      _ ≤ _ := (le_iSup₂ (r - s) (⟨hrs.le, le_rfl⟩ : r - s ∈ Set.Icc 0 (r - s))).trans horigin
  -- The datum has finite total mass almost surely (Tonelli and the first moment).
  have hjm : Measurable (fun q : Ω × ℝ => ENNReal.ofReal (f q.1 q.2)) := by
    have he : (fun q : Ω × ℝ => f q.1 q.2) = fun q => heat (r - s) (q.2 - y) *
        Z q.1 (⟨(s, y, r, q.2), hsr.le⟩, β) := funext fun q => hf q.1 q.2
    have hp : Measurable (fun q : Ω × ℝ => ((⟨(s, y, r, q.2), hsr.le⟩ : ↥timeOrderedQuadruples), β)) := by
      refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
      fun_prop
    have h0 : Measurable (fun q : Ω × ℝ => f q.1 q.2) := by
      rw [he]
      exact (measurable_heat.comp (measurable_const.prodMk
        (measurable_snd.sub measurable_const))).mul
        ((measurable_continuousMap_orderedQuad_eval Z hZ.1).comp (measurable_fst.prodMk hp))
    exact h0.ennreal_ofReal
  obtain ⟨C₁, -, hb₁⟩ := hmom 1 one_pos
  have hE : ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (f ω z)) ∂P < ⊤ := by
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    calc ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (f ω z) ∂P
        ≤ ∫⁻ z, ENNReal.ofReal (heat (r - s) (z - y)) *
            ENNReal.ofReal (C₁ * Real.exp (C₁ * β ^ 4 * (r - s))) := by
          refine lintegral_mono fun z => ?_
          calc ∫⁻ ω, ENNReal.ofReal (f ω z) ∂P
              ≤ ∫⁻ ω, ENNReal.ofReal (heat (r - s) (z - y)) *
                  ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ (1 : ℝ) ∂P := by
                refine lintegral_mono fun ω => ?_
                rw [hf, ENNReal.rpow_one, Real.enorm_eq_ofReal_abs,
                  ← ENNReal.ofReal_mul (HeatKernel.heat_nonneg _ _)]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_left (le_abs_self _) (HeatKernel.heat_nonneg _ _))
            _ = ENNReal.ofReal (heat (r - s) (z - y)) *
                  ∫⁻ ω, ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ (1 : ℝ) ∂P :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ _ := mul_le_mul_right (hb₁ z) _
      _ = (∫⁻ z, ENNReal.ofReal (heat (r - s) (z - y))) *
            ENNReal.ofReal (C₁ * Real.exp (C₁ * β ^ 4 * (r - s))) :=
          lintegral_mul_const _ ((measurable_heat.comp (measurable_const.prodMk
            (measurable_id.sub measurable_const))).ennreal_ofReal)
      _ < ⊤ := by
          rw [lintegral_heat_datum hrs y, one_mul]
          exact ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ ω ∂P, (∫⁻ z, ENNReal.ofReal (f ω z)) < ⊤ :=
    ae_lt_top hjm.lintegral_prod_right' hE.ne
  refine ⟨hmeas, hfpos.mono fun ω h z => (h z).le, ?_, fun p hp => ?_⟩
  · -- The datum is a nonzero finite measure, hence in ICM.
    filter_upwards [hfin, hfpos] with ω hω hpos
    have hgm : Measurable (fun z => ENNReal.ofReal (f ω z)) :=
      (f ω).continuous.measurable.ennreal_ofReal
    refine ⟨fun h0 => ?_, fun a _ => ?_⟩
    · have h := congrArg (fun μ : Measure ℝ => μ Set.univ) h0
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.coe_zero, Pi.zero_apply] at h
      have hpos' := (lintegral_pos_iff_support hgm (μ := volume)).2 (by
        have hs : Function.support (fun z => ENNReal.ofReal (f ω z)) = Set.univ :=
          Set.eq_univ_of_forall fun z => by
            simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
            exact hpos z
        rw [hs, Real.volume_univ]
        exact ENNReal.zero_lt_top)
      rw [h] at hpos'
      exact lt_irrefl _ hpos'
    · rw [lintegral_withDensity_eq_lintegral_mul _ hgm
        (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2))))]
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hω
      simp only [Pi.mul_apply]
      calc ENNReal.ofReal (f ω x) * ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
          ≤ ENNReal.ofReal (f ω x) * 1 := by
            gcongr
            exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by
              have : 0 ≤ a * x ^ 2 := by positivity
              linarith))
        _ = ENNReal.ofReal (f ω x) := mul_one _
  · -- BG moments, uniformly in space.
    obtain ⟨C, -, hb⟩ := hmom p hp
    refine ⟨1, one_pos, ?_⟩
    have hK : ∀ z : ℝ, ENNReal.ofReal (Real.exp (-(1 * |z|))) * ∫⁻ ω, ‖f ω z‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (heat (r - s) 0) ^ p *
          ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (r - s))) := by
      intro z
      have h1 : ENNReal.ofReal (Real.exp (-(1 * |z|))) ≤ 1 :=
        ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by
          have := abs_nonneg z
          linarith))
      have h2 : ∫⁻ ω, ‖f ω z‖ₑ ^ p ∂P ≤ ENNReal.ofReal (heat (r - s) 0) ^ p *
          ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (r - s))) := by
        calc ∫⁻ ω, ‖f ω z‖ₑ ^ p ∂P
            = ∫⁻ ω, ENNReal.ofReal (heat (r - s) (z - y)) ^ p *
                ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ p ∂P := by
              refine lintegral_congr fun ω => ?_
              rw [hf, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
                Real.enorm_of_nonneg (HeatKernel.heat_nonneg _ _)]
          _ = ENNReal.ofReal (heat (r - s) (z - y)) ^ p *
                ∫⁻ ω, ‖Z ω (⟨(s, y, r, z), hsr.le⟩, β)‖ₑ ^ p ∂P :=
              lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
          _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal (heat_le_heat_zero_datum _ hrs)) hp.le) (hb z)
      calc _ ≤ 1 * (ENNReal.ofReal (heat (r - s) 0) ^ p *
            ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (r - s)))) := mul_le_mul' h1 h2
        _ = _ := one_mul _
    exact (iSup_le hK).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top)

end GreensCDRP
end
