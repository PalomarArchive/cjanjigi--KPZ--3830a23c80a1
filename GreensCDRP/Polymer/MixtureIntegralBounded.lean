module

public import GreensCDRP.Polymer.MixtureIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Bounded signed tests for the endpoint mixture -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set PathLaws
open scoped ENNReal

private theorem greenFunction_nonneg_of_isP2PPolymer
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x h Q) :
    0 ≤ greenFunction z β s y t x h := by
  -- The empty interior grid reads the positive denominator in `eq:p2pdef`.
  let τ : Fin 2 → ↥(Icc s t) := ![⟨s, le_rfl, h.le⟩, ⟨t, h.le, le_rfl⟩]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact h
  obtain ⟨hden, _, _⟩ := hQ 0 τ hτ rfl rfl
  have hz : 0 ≤ normalizedGreen z β s y t x h.le := hden.le
  have hheat : 0 ≤ heat (t - s) (x - y) := by
    rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
    positivity
  exact mul_nonneg hheat hz

/-- eq:m2mdef: bounded signed tests satisfy the integrable normalized mixture expectation formula. -/
theorem integral_isM2MPolymer_of_bounded (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
    (Q : ℝ → ℝ → PathLaw s t) (M : PathLaw s t)
    (hM : IsM2MPolymer z β s t h μ ζ Q M) (F : Path s t → ℝ)
    (hF : Measurable F ∧ ∃ C : ℝ, ∀ X, |F X| ≤ C) :
    (∀ y x, Integrable F (Q y x).toMeasure) ∧ Integrable F M.toMeasure ∧
    (∀ᵐ y ∂μ, Integrable (fun x => greenFunction z β s y t x h *
      (∫ X, F X ∂(Q y x).toMeasure)) ζ) ∧
    Integrable (fun y => ∫ x, greenFunction z β s y t x h *
      (∫ X, F X ∂(Q y x).toMeasure) ∂ζ) μ ∧
    (∫ X, F X ∂M.toMeasure) = (measureToMeasurePartitionFunction z β s t h μ ζ).toReal⁻¹ *
      ∫ y, ∫ x, greenFunction z β s y t x h * (∫ X, F X ∂(Q y x).toMeasure) ∂ζ ∂μ := by
  let : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hM.1.1)
  let : SigmaFinite ζ := sigmaFinite_of_mem_icm_union_zero (Or.inl hM.1.2.1)
  obtain ⟨hFm, C, hC⟩ := hF
  let B := |C|
  have hB : 0 ≤ B := abs_nonneg C
  have hFB (X) : |F X| ≤ B := (hC X).trans (le_abs_self C)
  -- Bounded tests are integrable under every path probability law.
  have htest (G : Path s t → ℝ) (hG : Measurable G) (hGB : ∀ X, |G X| ≤ B)
      (N : PathLaw s t) : Integrable G N.toMeasure := by
    apply (integrable_const B).mono' hG.aestronglyMeasurable
    exact ae_of_all _ fun X => (Real.norm_eq_abs (G X)).symm ▸ hGB X
  have hFQ (y x) := htest F hFm hFB (Q y x)
  have hFM := htest F hFm hFB M
  let k : ℝ × ℝ → ℝ := fun p => greenFunction z β s p.1 t p.2 h
  have hk : Measurable k :=
    ((continuous_heat_mul_rnField_space z s t β h).comp continuous_swap).measurable
  have hk0 (p) : 0 ≤ k p :=
    greenFunction_nonneg_of_isP2PPolymer z β s p.1 t p.2 h (Q p.1 p.2)
      (hM.2.1 p.1 p.2)
  -- Tonelli identifies the partition mass; its finiteness precedes real conversion.
  have hpartition : (∫⁻ p, ENNReal.ofReal (k p) ∂μ.prod ζ) =
      measureToMeasurePartitionFunction z β s t h μ ζ := by
    simpa only [measureToMeasurePartitionFunction, superposition, k, greenFunction, normalizedGreen] using
      lintegral_prod_symm' (μ := μ) (ν := ζ) _ hk.ennreal_ofReal
  have hki : Integrable k (μ.prod ζ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable
      (ae_of_all _ hk0)).mp
    rw [hpartition]
    exact hM.2.2.2.1.ne
  let J (G : Path s t → ℝ) : ℝ × ℝ → ℝ :=
    fun p => k p * ∫ X, G X ∂(Q p.1 p.2).toMeasure
  -- Apply the accepted nonnegative formula, using the bound B times the Green weight.
  have hnonneg (G : Path s t → ℝ) (hG : Measurable G) (hG0 : ∀ X, 0 ≤ G X)
      (hGB : ∀ X, |G X| ≤ B) :
      Integrable (J G) (μ.prod ζ) ∧
        (∫ X, G X ∂M.toMeasure) = (measureToMeasurePartitionFunction z β s t h μ ζ).toReal⁻¹ *
          ∫ p, J G p ∂μ.prod ζ := by
    have hGi (N : PathLaw s t) := htest G hG hGB N
    have he (N : PathLaw s t) : (∫ X, G X ∂N.toMeasure) =
        (∫⁻ X, ENNReal.ofReal (G X) ∂N.toMeasure).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hG.aestronglyMeasurable
    have hQm : Measurable (fun p : ℝ × ℝ => (Q p.1 p.2).toMeasure) :=
      Measure.measurable_measure.mpr (fun A hA => (hM.2.2.2.2 A hA).1)
    have hEm : Measurable (fun p : ℝ × ℝ => ∫ X, G X ∂(Q p.1 p.2).toMeasure) := by
      simp_rw [he]
      exact ((Measure.measurable_lintegral hG.ennreal_ofReal).comp hQm).ennreal_toReal
    have hE0 (p : ℝ × ℝ) : 0 ≤ ∫ X, G X ∂(Q p.1 p.2).toMeasure :=
      integral_nonneg hG0
    have hEB (p : ℝ × ℝ) : |∫ X, G X ∂(Q p.1 p.2).toMeasure| ≤ B := by
      have hb := norm_integral_le_of_norm_le_const (μ := (Q p.1 p.2).toMeasure) (f := G)
          (ae_of_all _ fun X => (Real.norm_eq_abs (G X)).symm ▸ hGB X)
      rw [Real.norm_eq_abs] at hb
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hb
    have hJm : Measurable (J G) := hk.mul hEm
    have hJi : Integrable (J G) (μ.prod ζ) := by
      apply (hki.mul_const B).mono' (hk.mul hEm).aestronglyMeasurable
      exact ae_of_all _ fun p => by
        change ‖k p * (∫ X, G X ∂(Q p.1 p.2).toMeasure)‖ ≤ k p * B
        rw [norm_mul, Real.norm_of_nonneg (hk0 p), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hEB p) (hk0 p)
    have hJ0 (p) : 0 ≤ J G p := mul_nonneg (hk0 p) (hE0 p)
    have hnum : (∫⁻ y, ∫⁻ x, ENNReal.ofReal (greenFunction z β s y t x h) *
        (∫⁻ X, ENNReal.ofReal (G X) ∂(Q y x).toMeasure) ∂ζ ∂μ) =
        ENNReal.ofReal (∫ p, J G p ∂μ.prod ζ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ hJ0),
        lintegral_prod _ hJm.ennreal_ofReal.aemeasurable]
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro x
      change _ = ENNReal.ofReal (k (y, x) * ∫ X, G X ∂(Q y x).toMeasure)
      rw [ENNReal.ofReal_mul (hk0 (y, x)),
        ofReal_integral_eq_lintegral_ofReal (hGi (Q y x)) (ae_of_all _ hG0)]
    refine ⟨hJi, ?_⟩
    rw [he M, lintegral_isM2MPolymer_provider z β s t h μ ζ Q M hM
      (fun X => ENNReal.ofReal (G X)) hG.ennreal_ofReal, hnum,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (integral_nonneg hJ0)]
  -- Decompose the signed test into its positive and negative parts.
  let Fp : Path s t → ℝ := fun X => max (F X) 0
  let Fn : Path s t → ℝ := fun X => max (-F X) 0
  have hFp : Measurable Fp := hFm.max measurable_const
  have hFn : Measurable Fn := hFm.neg.max measurable_const
  have hFp0 (X) : 0 ≤ Fp X := le_max_right _ _
  have hFn0 (X) : 0 ≤ Fn X := le_max_right _ _
  have hFpB (X) : |Fp X| ≤ B := by
    rw [abs_of_nonneg (hFp0 X)]
    exact max_le ((le_abs_self _).trans (hFB X)) hB
  have hFnB (X) : |Fn X| ≤ B := by
    rw [abs_of_nonneg (hFn0 X)]
    exact max_le ((neg_le_abs _).trans (hFB X)) hB
  have hp := hnonneg Fp hFp hFp0 hFpB
  have hn := hnonneg Fn hFn hFn0 hFnB
  have hsplit (X) : F X = Fp X - Fn X :=
    (max_zero_sub_max_neg_zero_eq_self (F X)).symm
  have hint (N : PathLaw s t) : (∫ X, F X ∂N.toMeasure) =
      (∫ X, Fp X ∂N.toMeasure) - ∫ X, Fn X ∂N.toMeasure := by
    rw [← integral_sub (htest Fp hFp hFpB N) (htest Fn hFn hFnB N)]
    exact integral_congr_ae (ae_of_all _ hsplit)
  have hJsplit : J F = fun p => J Fp p - J Fn p := by
    funext p
    dsimp only [J]
    rw [hint, mul_sub]
  -- Subtract integrable numerators, then use Fubini in the required endpoint order.
  have hJi : Integrable (J F) (μ.prod ζ) := by
    rw [hJsplit]
    exact hp.1.sub hn.1
  refine ⟨hFQ, hFM, hJi.prod_right_ae, hJi.integral_prod_left, ?_⟩
  rw [← integral_prod (J F) hJi, hint M, hp.2, hn.2, hJsplit,
    integral_sub hp.1 hn.1, mul_sub]

end GreensCDRP

end
