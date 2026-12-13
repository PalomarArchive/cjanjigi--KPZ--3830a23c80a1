module

public import PathLaws.Measure.IndependentKernel
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PathLaws

/-- Integrating the independent future and middle blocks gives the conditional
response to the early block, as in the corrected conditional law `b419`. -/
theorem conditional_three_blocks
    {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M F : Type*} [MeasurableSpace M] [MeasurableSpace F]
    [MeasurableSpace X]
    (H : MeasurableSpace Ω) (hH : H ≤ mΩ)
    (U : Ω → M) (V : Ω → F) (Z : Ω → X)
    (hUV : Measurable[mΩ] (fun ω => (U ω, V ω)))
    (hZ : Measurable[H] Z)
    (νM : Measure M) [IsProbabilityMeasure νM]
    (νF : Measure F) [IsProbabilityMeasure νF]
    (hlaw : @Measure.map Ω (M × F) mΩ inferInstance
      (fun ω => (U ω, V ω)) μ = νM.prod νF)
    (hind : Indep H
      (MeasurableSpace.comap (fun ω => (U ω, V ω)) inferInstance) μ)
    (G : X × M → X) (hG : Measurable G)
    (Φ : F × X → ℝ) (hΦ : Measurable Φ)
    (hb : ∃ C : ℝ, ∀ z, |Φ z| ≤ C) :
    let test := fun ω => Φ (V ω, G (Z ω, U ω))
    let response := fun ω =>
      ∫ m, ∫ f, Φ (f, G (Z ω, m)) ∂νF ∂νM
    (∀ x m, Integrable (fun f => Φ (f, G (x, m))) νF) ∧
    (∀ x, Integrable
      (fun m => ∫ f, Φ (f, G (x, m)) ∂νF) νM) ∧
    Integrable test μ ∧ Integrable response μ ∧
    μ[test | H] =ᵐ[μ] response := by
  obtain ⟨C, hC⟩ := hb
  let J : X × (M × F) → ℝ := fun q => Φ (q.2.2, G (q.1, q.2.1))
  have hJ : Measurable J :=
    hΦ.comp (measurable_snd.snd.prodMk (hG.comp
      (measurable_fst.prodMk measurable_snd.fst)))
  have hJi (x : X) : Integrable (fun p => J (x, p)) (νM.prod νF) :=
    ⟨(hJ.comp measurable_prodMk_left).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun p => hC _)⟩
  have hinner (x : X) (m : M) : Integrable (fun f => Φ (f, G (x, m))) νF :=
    ⟨(hΦ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun f => hC _)⟩
  have hmean : Measurable (fun x => ∫ p, J (x, p) ∂νM.prod νF) :=
    hJ.stronglyMeasurable.integral_prod_right'.measurable
  have hfub (x : X) : (∫ p, J (x, p) ∂νM.prod νF) =
      ∫ m, ∫ f, Φ (f, G (x, m)) ∂νF ∂νM :=
    integral_prod _ (hJi x)
  have hresponse : Measurable[H] (fun ω =>
      ∫ m, ∫ f, Φ (f, G (Z ω, m)) ∂νF ∂νM) := by
    simp_rw [← hfub]
    exact hmean.comp hZ
  -- Boundedness supplies all section and outer integrability statements.
  have hbound (x : X) : ‖∫ p, J (x, p) ∂νM.prod νF‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := νM.prod νF) (f := fun p => J (x, p))
        (ae_of_all _ fun p => hC _)
  have htest : Measurable[mΩ] (fun ω => Φ (V ω, G (Z ω, U ω))) :=
    hΦ.comp (hUV.snd.prodMk (hG.comp ((hZ.mono hH le_rfl).prodMk hUV.fst)))
  have htestI : Integrable (fun ω => Φ (V ω, G (Z ω, U ω))) μ :=
    ⟨htest.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun ω => hC _)⟩
  have hresponseI : Integrable (fun ω =>
      ∫ m, ∫ f, Φ (f, G (Z ω, m)) ∂νF ∂νM) μ := by
    refine ⟨(hresponse.mono hH le_rfl).aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded (C := C)
    exact ae_of_all _ fun ω => by rw [← hfub]; exact hbound _
  refine ⟨hinner, fun x => (hJi x).integral_prod_left, htestI, hresponseI, ?_⟩
  -- Test against each early event using the independent random-kernel identity.
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hH htestI
    (fun _ _ _ => hresponseI.integrableOn) _ hresponse.aestronglyMeasurable
  intro s hs _
  let B := MeasurableSpace.comap (fun ω => (U ω, V ω)) inferInstance
  let K : Kernel[mΩ] Ω (M × F) := Kernel.deterministic (fun ω => (U ω, V ω)) hUV
  have hKB (t : Set (M × F)) (ht : MeasurableSet t) :
      Measurable[B] (fun ω => K ω t) := by
    change Measurable[B] (fun ω => Measure.dirac (U ω, V ω) t)
    simp_rw [Measure.dirac_apply' _ ht]
    exact (measurable_const.indicator ht).comp (Measurable.of_comap_le le_rfl)
  have hKP (t : Set (M × F)) (ht : MeasurableSet t) :
      (∫⁻ ω, K ω t ∂μ) = (νM.prod νF) t := by
    change (∫⁻ ω, Measure.dirac (U ω, V ω) t ∂μ) = _
    simp_rw [Measure.dirac_apply' _ ht]
    change (∫⁻ ω, ((fun ω => (U ω, V ω)) ⁻¹' t).indicator
      (fun _ => (1 : ℝ≥0∞)) ω ∂μ) = _
    rw [lintegral_indicator (hUV ht), lintegral_one,
      Measure.restrict_apply_univ, ← hlaw, Measure.map_apply hUV ht]
  let T : Ω × (M × F) → ℝ := fun q => s.indicator (fun ω => J (Z ω, q.2)) q.1
  have hT : Measurable[H.prod inferInstance] T := by
    exact (hJ.comp ((hZ.comp measurable_fst).prodMk measurable_snd)).indicator
      (hs.preimage measurable_fst)
  have hTB : ∃ D : ℝ, ∀ q, |T q| ≤ D := by
    refine ⟨max C 0, fun q => ?_⟩
    by_cases hq : q.1 ∈ s
    · simpa only [T, indicator_of_mem hq] using (hC _).trans (le_max_left C 0)
    · simp only [T, indicator_of_notMem hq, abs_zero, le_max_iff, le_refl, or_true]
  have heq := (integral_independent_kernel (mΩ := mΩ) μ B H
    hUV.comap_le hH hind.symm K hKB ⟨νM.prod νF, inferInstance⟩ hKP T hT hTB).2.2.2
  have hleft (ω : Ω) : (∫ p, T (ω, p) ∂K ω) =
      s.indicator (fun ω => Φ (V ω, G (Z ω, U ω))) ω := by
    have hsec : Measurable (fun p : M × F => T (ω, p)) :=
      hT.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.deterministic_apply, integral_dirac' (fun p => T (ω, p))
      (U ω, V ω) hsec.stronglyMeasurable]
    rfl
  have hright (ω : Ω) : (∫ p, T (ω, p) ∂νM.prod νF) =
      s.indicator (fun ω => ∫ m, ∫ f, Φ (f, G (Z ω, m)) ∂νF ∂νM) ω := by
    by_cases hω : ω ∈ s
    · simp only [T, indicator_of_mem hω]; exact hfub _
    · simp only [T, indicator_of_notMem hω, integral_zero]
  change (∫ ω, ∫ p, T (ω, p) ∂K ω ∂μ) =
    ∫ ω, ∫ p, T (ω, p) ∂νM.prod νF ∂μ at heq
  simp_rw [hleft, hright] at heq
  simpa only [integral_indicator (hH _ hs)] using heq.symm

end PathLaws
