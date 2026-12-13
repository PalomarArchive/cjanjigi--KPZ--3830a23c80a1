module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PathLaws

/-- Independent past kernels average to the product law, as used in `1to1`. -/
private theorem independent_kernel_trim
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hind : Indep A B μ) (K : Kernel[mΩ] Ω X) [IsMarkovKernel K]
    (hK : ∀ C, MeasurableSet C → Measurable[A] (fun ω => K ω C))
    (P : ProbabilityMeasure X)
    (hP : ∀ C, MeasurableSet C → ∫⁻ ω, K ω C ∂μ = (P : Measure X) C) :
    (μ ⊗ₘ K).trim (sup_le_sup (MeasurableSpace.comap_mono hB) le_rfl) =
      (μ.trim hB).prod (P : Measure X) := by
  -- Independence identifies the measure of every measurable rectangle.
  apply Measure.ext_prod
  intro s t hs ht
  rw [trim_measurableSet_eq _ (hs.prod ht),
    Measure.compProd_apply_prod (hB _ hs) ht, Measure.prod_prod,
    trim_measurableSet_eq _ hs]
  have hindicator : Measurable[B] (s.indicator (fun _ : Ω => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    hB hA hind.symm hindicator (hK t ht)
  have heq : (fun ω => s.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω * K ω t) =
      s.indicator (fun ω => K ω t) := by
    funext ω
    simpa only [one_mul] using
      (indicator_mul_left s (fun _ : Ω => (1 : ℝ≥0∞))
        (fun ω => K ω t) (i := ω)).symm
  rw [heq] at hmul
  simpa only [lintegral_indicator (hB _ hs), lintegral_one,
    Measure.restrict_apply_univ, hP t ht] using hmul

/-- A bounded test of independent future data has the same mean under the random
past kernel and its mean law; this is the integration step in `1to1`. -/
theorem integral_independent_kernel
    {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace X]
    (A B : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hind : Indep A B μ)
    (K : Kernel[mΩ] Ω X) [IsMarkovKernel K]
    (hK : ∀ C, MeasurableSet C →
      Measurable[A] (fun ω => K ω C))
    (P : ProbabilityMeasure X)
    (hP : ∀ C, MeasurableSet C → ∫⁻ ω, K ω C ∂μ = (P : Measure X) C)
    (H : Ω × X → ℝ)
    (hH : Measurable[B.prod inferInstance] H)
    (hb : ∃ C : ℝ, ∀ z, |H z| ≤ C) :
    (∀ ω, Integrable (fun x => H (ω, x)) (K ω) ∧
      Integrable (fun x => H (ω, x)) (P : Measure X)) ∧
    Integrable (fun ω => ∫ x, H (ω, x) ∂K ω) μ ∧
    Integrable (fun ω => ∫ x, H (ω, x) ∂(P : Measure X)) μ ∧
    (∫ ω, ∫ x, H (ω, x) ∂K ω ∂μ) =
      ∫ ω, ∫ x, H (ω, x) ∂(P : Measure X) ∂μ := by
  obtain ⟨C, hC⟩ := hb
  have hle : B.prod (inferInstance : MeasurableSpace X) ≤
      mΩ.prod (inferInstance : MeasurableSpace X) :=
    sup_le_sup (MeasurableSpace.comap_mono hB) le_rfl
  have hHm : @Measurable _ _ (mΩ.prod inferInstance) _ H := hH.mono hle le_rfl
  have hbound : ∀ z, ‖H z‖ ≤ C := fun z => (hC z)
  -- Bounded measurable tests are integrable under every probability involved.
  have hsection (ω : Ω) : Measurable (fun x => H (ω, x)) :=
    hHm.comp measurable_prodMk_left
  have hIK : ∀ ω, Integrable (fun x => H (ω, x)) (K ω) :=
    fun ω => ⟨(hsection ω).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun x => hbound (ω, x))⟩
  have hIP : ∀ ω, Integrable (fun x => H (ω, x)) (P : Measure X) :=
    fun ω => ⟨(hsection ω).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun x => hbound (ω, x))⟩
  have houterK : Integrable (fun ω => ∫ x, H (ω, x) ∂K ω) μ :=
    ⟨hHm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun ω => by
        simpa using norm_integral_le_of_norm_le_const
          (μ := K ω) (ae_of_all _ fun x => hbound (ω, x)))⟩
  have houterP : Integrable (fun ω => ∫ x, H (ω, x) ∂(P : Measure X)) μ :=
    ⟨(hH.stronglyMeasurable.integral_prod_right'.mono hB).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun ω => by
        simpa using norm_integral_le_of_norm_le_const
          (μ := (P : Measure X)) (ae_of_all _ fun x => hbound (ω, x)))⟩
  refine ⟨fun ω => ⟨hIK ω, hIP ω⟩, houterK, houterP, ?_⟩
  -- Product-measure uniqueness extends the rectangle calculation to the test.
  have hjointK : Integrable H (μ ⊗ₘ K) :=
    ⟨hHm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hbound)⟩
  rw [← Measure.integral_compProd hjointK, integral_trim hle hH.stronglyMeasurable,
    independent_kernel_trim (mΩ := mΩ) μ A B hA hB hind K hK P hP]
  have htrimP : Integrable H
      ((μ.trim hB).prod (P : Measure X)) :=
    ⟨hH.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hbound)⟩
  rw [integral_prod H htrimP, ← integral_trim hB hH.stronglyMeasurable.integral_prod_right']

end PathLaws
