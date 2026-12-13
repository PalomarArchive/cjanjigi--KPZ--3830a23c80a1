module

public import GreensCDRP.Polymer.InteriorEvaluationExt
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Topology.ICM.Basic
public import GreensCDRP.Polymer.MixtureEventVariationAux
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.GaussianAdapters.HeatKernel

/-! The eventwise four-term estimate in `prop:m2mbasic(v)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Each measurable path event satisfies the finite crossed-partition
four-term variation estimate of `prop:m2mbasic`, part (v). -/
theorem m2mPolymer_apply_sub_le : ∀ (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t) (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ),
    (∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le) → ∀ (M₁ M₂ : PathLaw s t) (Q₁ Q₂ : ℝ → ℝ → PathLaw s t)
    (hM₁ : IsM2MPolymer z β s t h μ₁ ζ₁ Q₁ M₁) (hM₂ : IsM2MPolymer z β s t h μ₂ ζ₂ Q₂ M₂),
    let h₁ := hM₁.1
    let h₂ := hM₂.1
    letI : IsFiniteMeasureOnCompacts μ₁ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.1)
    letI : IsFiniteMeasureOnCompacts ζ₁ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.2.1)
    letI : IsFiniteMeasureOnCompacts μ₂ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.1)
    letI : IsFiniteMeasureOnCompacts ζ₂ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.2.1)
    let a₁₁ := measureToMeasurePartitionFunction z β s t h μ₁ ζ₁
    let a₁₂ := measureToMeasurePartitionFunction z β s t h μ₁ ζ₂
    let a₂₂ := measureToMeasurePartitionFunction z β s t h μ₂ ζ₂
    0 < a₁₂ ∧ (a₁₂ < ∞ → ∀ E : Set (Path s t), MeasurableSet E →
      ENNReal.ofReal (|((M₁.toMeasure E).toReal - (M₂.toMeasure E).toReal)|) ≤
        measureToMeasurePartitionFunction z β s t h μ₁ (formalTV ζ₂ ζ₁) / a₁₁ +
        a₁₂ * ((a₁₁⁻¹ - a₁₂⁻¹) + (a₁₂⁻¹ - a₁₁⁻¹)) +
        measureToMeasurePartitionFunction z β s t h (formalTV μ₂ μ₁) ζ₂ / a₁₂ +
        a₂₂ * ((a₁₂⁻¹ - a₂₂⁻¹) + (a₂₂⁻¹ - a₁₂⁻¹))) := by
  intro z β s t h μ₁ ζ₁ μ₂ ζ₂ hp M₁ M₂ Q₁ Q₂ hM₁ hM₂
  let h₁ := hM₁.1
  let h₂ := hM₂.1
  let : IsFiniteMeasureOnCompacts μ₁ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.1)
  let : IsFiniteMeasureOnCompacts ζ₁ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.2.1)
  let : IsFiniteMeasureOnCompacts μ₂ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.1)
  let : IsFiniteMeasureOnCompacts ζ₂ := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.2.1)
  let a₁₁ := measureToMeasurePartitionFunction z β s t h μ₁ ζ₁
  let a₁₂ := measureToMeasurePartitionFunction z β s t h μ₁ ζ₂
  let a₂₂ := measureToMeasurePartitionFunction z β s t h μ₂ ζ₂
  -- Uniqueness identifies the point-to-point laws at every endpoint pair.
  have hQ : Q₂ = Q₁ := funext fun y => funext fun x =>
    GreensCDRP.eq_of_isP2PPolymer_provider z β s y t x h _ _ (hM₂.2.1 y x) (hM₁.2.1 y x)
  have hM₂' : IsM2MPolymer z β s t h μ₂ ζ₂ Q₁ M₂ := by
    rw [← hQ]
    exact hM₂
  let k : ℝ × ℝ → ℝ := fun p => greenFunction z β s p.1 t p.2 h
  have hk : Measurable k := by
    exact ((continuous_heat_mul_rnField_space z s t β h).comp
      (continuous_snd.prodMk continuous_fst)).measurable
  have hkpos (p : ℝ × ℝ) : 0 < k p := by
    apply mul_pos _ (hp s p.1 t p.2 h)
    rw [heat_eq_centered_gaussianPDFReal (sub_pos.mpr h)]
    exact gaussianPDFReal_pos _ _ _ (by
      exact ne_of_gt (show (0 : ℝ≥0) < ⟨t - s, (sub_pos.mpr h).le⟩ from
        sub_pos.mpr h))
  have hkm : Measurable (fun p => ENNReal.ofReal (k p)) := hk.ennreal_ofReal
  have hpartition (μ ζ : Measure ℝ) [SFinite μ] [SFinite ζ] :
      (∫⁻ p, ENNReal.ofReal (k p) ∂μ.prod ζ) = measureToMeasurePartitionFunction z β s t h μ ζ := by
    simpa only [measureToMeasurePartitionFunction, superposition, k, greenFunction, normalizedGreen] using
      lintegral_prod_symm' (μ := μ) (ν := ζ) _ hkm
  -- Positivity needs only nonzero boundary measures, even for infinite crossed mass.
  have hcross : 0 < a₁₂ := by
    change 0 < measureToMeasurePartitionFunction z β s t h μ₁ ζ₂
    rw [← hpartition μ₁ ζ₂, lintegral_pos_iff_support hkm]
    have hsupp : Function.support (fun p => ENNReal.ofReal (k p)) = univ :=
      eq_univ_of_forall fun p => Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (hkpos p)).ne'
    rw [hsupp, ← univ_prod_univ, Measure.prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.mpr ⟨Measure.measure_univ_pos.mpr h₁.1.1,
      Measure.measure_univ_pos.mpr h₂.2.1.1⟩
  refine ⟨hcross, ?_⟩
  intro hcrossfin E hE
  -- The event weight lies between zero and the Green kernel.
  let f : ℝ × ℝ → ℝ := fun p => k p * ((Q₁ p.1 p.2).toMeasure E).toReal
  have hf : Measurable f := hk.mul (hM₁.2.2.2.2 E hE).1.ennreal_toReal
  have hfpos (p : ℝ × ℝ) : 0 ≤ f p := mul_nonneg (hkpos p).le ENNReal.toReal_nonneg
  have hfeq (p : ℝ × ℝ) : ENNReal.ofReal (f p) =
      ENNReal.ofReal (k p) * (Q₁ p.1 p.2).toMeasure E := by
    change ENNReal.ofReal (k p * ((Q₁ p.1 p.2).toMeasure E).toReal) = _
    rw [ENNReal.ofReal_mul (hkpos p).le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfle (p : ℝ × ℝ) : ENNReal.ofReal (f p) ≤ ENNReal.ofReal (k p) := by
    rw [hfeq]
    exact mul_le_of_le_one_right' (prob_le_one)
  have hfi (μ ζ : Measure ℝ) [SFinite μ] [SFinite ζ]
      (hmass : measureToMeasurePartitionFunction z β s t h μ ζ < ∞) : Integrable f (μ.prod ζ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hfpos)).mp
    exact ((lintegral_mono hfle).trans_lt ((hpartition μ ζ).symm ▸ hmass)).ne
  have hi₁₁ := hfi μ₁ ζ₁ hM₁.2.2.2.1
  have hi₁₂ := hfi μ₁ ζ₂ hcrossfin
  have hi₂₂ := hfi μ₂ ζ₂ hM₂.2.2.2.1
  have hint (μ ζ : Measure ℝ) (hi : Integrable f (μ.prod ζ)) :
      ENNReal.ofReal (∫ p, f p ∂μ.prod ζ) = ∫⁻ p, ENNReal.ofReal (f p) ∂μ.prod ζ :=
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hfpos)
  have hmass (μ ζ : Measure ℝ) [SFinite μ] [SFinite ζ]
      (hi : Integrable f (μ.prod ζ)) :
      ENNReal.ofReal (∫ p, f p ∂μ.prod ζ) ≤ measureToMeasurePartitionFunction z β s t h μ ζ := by
    rw [hint μ ζ hi, ← hpartition μ ζ]
    exact lintegral_mono hfle
  have hlaw (μ ζ : Measure ℝ) [SFinite μ] [SFinite ζ] (M : PathLaw s t)
      (hM : IsM2MPolymer z β s t h μ ζ Q₁ M) (hi : Integrable f (μ.prod ζ)) :
      (M.toMeasure E).toReal = (∫ p, f p ∂μ.prod ζ) *
        (measureToMeasurePartitionFunction z β s t h μ ζ).toReal⁻¹ := by
    have hnum : (∫⁻ y, ∫⁻ x, ENNReal.ofReal (k (y, x)) *
        (Q₁ y x).toMeasure E ∂ζ ∂μ) = ENNReal.ofReal (∫ p, f p ∂μ.prod ζ) := by
      rw [hint μ ζ hi, lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
      simp only [hfeq]
    rw [(hM.2.2.2.2 E hE).2]
    change ((measureToMeasurePartitionFunction z β s t h μ ζ)⁻¹ *
      (∫⁻ y, ∫⁻ x, ENNReal.ofReal (k (y, x)) *
        (Q₁ y x).toMeasure E ∂ζ ∂μ)).toReal = _
    rw [hnum, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (integral_nonneg hfpos), mul_comm]
  -- First change the terminal boundary and integrate its formal variation.
  let : IsFiniteMeasureOnCompacts (formalTV ζ₂ ζ₁) := ⟨fun {K} hK => by
    apply (Measure.le_iff'.mp (formalTV_le_add ζ₂ ζ₁) K).trans_lt
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hterminal : ENNReal.ofReal |(∫ p, f p ∂μ₁.prod ζ₁) - ∫ p, f p ∂μ₁.prod ζ₂| ≤
      measureToMeasurePartitionFunction z β s t h μ₁ (formalTV ζ₂ ζ₁) := by
    refine (MixtureEventVariation.integral_sub_le μ₁ ζ₁ ζ₂ f hf hfpos hi₁₁ hi₁₂).trans ?_
    rw [← hpartition μ₁ (formalTV ζ₂ ζ₁),
      lintegral_prod _ hkm.aemeasurable]
    exact lintegral_mono fun y => lintegral_mono fun x => hfle (y, x)
  -- Then change the initial boundary, applying the same bound with variables reversed.
  have hinitial : ENNReal.ofReal |(∫ p, f p ∂μ₁.prod ζ₂) - ∫ p, f p ∂μ₂.prod ζ₂| ≤
      measureToMeasurePartitionFunction z β s t h (formalTV μ₂ μ₁) ζ₂ := by
    have hb := MixtureEventVariation.integral_sub_le ζ₂ μ₁ μ₂ (fun p => f p.swap)
      (hf.comp measurable_swap) (fun p => hfpos p.swap) hi₁₂.swap hi₂₂.swap
    simp only [integral_prod_swap] at hb
    refine hb.trans ?_
    change _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k (y, x)) ∂formalTV μ₂ μ₁ ∂ζ₂
    exact lintegral_mono fun x => lintegral_mono fun y => hfle (y, x)
  -- Insert the crossed normalized event integral and use the triangle inequality.
  have hfirst := MixtureEventVariation.normalized_sub_le a₁₁ a₁₂
    hM₁.2.2.1 hM₁.2.2.2.1 hcross
    _ _ (integral_nonneg hfpos) (hmass μ₁ ζ₂ hi₁₂) _ hterminal
  have hsecond := MixtureEventVariation.normalized_sub_le a₁₂ a₂₂
    hcross hcrossfin hM₂.2.2.1
    _ _ (integral_nonneg hfpos) (hmass μ₂ ζ₂ hi₂₂) _ hinitial
  rw [hlaw μ₁ ζ₁ M₁ hM₁ hi₁₁, hlaw μ₂ ζ₂ M₂ hM₂' hi₂₂]
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le
    ((∫ p, f p ∂μ₁.prod ζ₁) * a₁₁.toReal⁻¹)
    ((∫ p, f p ∂μ₁.prod ζ₂) * a₁₂.toReal⁻¹)
    ((∫ p, f p ∂μ₂.prod ζ₂) * a₂₂.toReal⁻¹))).trans
      ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans
        ((add_le_add hfirst hsecond).trans_eq (by
          dsimp only [a₁₁, a₁₂, a₂₂]
          simp only [add_assoc])))

end GreensCDRP

end
