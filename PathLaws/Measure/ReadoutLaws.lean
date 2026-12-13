module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PathLaws.Measure.IndependentKernel

/-! Laws and bounded integrals of measurable readouts. -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- `SHE-kernel`: a jointly measurable readout has a measurable family of laws. -/
theorem measurable_readout_law {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) [SFinite μ] (F : X × Y → Z) (hF : Measurable F) :
    Measurable (fun x => Measure.map (fun y => F (x, y)) μ) := by
  -- Map each product section through the jointly measurable readout.
  have hm := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := μ) :
      Measurable (fun x : X => Measure.map (Prod.mk x) μ))
  simpa only [Measure.map_map hF measurable_prodMk_left, Function.comp_def] using hm

/-- `eq:cov.shift`: equal readouts on two conull subtype domains have the same law. -/
theorem subtype_readout_law_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p q : X → Prop) (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) (μp : Measure {x // p x}) (μq : Measure {x // q x})
    (hpm : Measure.map Subtype.val μp = μ) (hqm : Measure.map Subtype.val μq = μ)
    (F : {x // p x} → Y) (G : {x // q x} → Y)
    (hF : Measurable F) (hG : Measurable G)
    (hfullp : ∀ᵐ x ∂μ, p x) (hfullq : ∀ᵐ x ∂μ, q x)
    (heq : ∀ᵐ x ∂μ, ∀ (hx : p x) (hy : q x), F ⟨x, hx⟩ = G ⟨x, hy⟩) :
    Measure.map F μp = Measure.map G μq := by
  -- Compare the images of each event in the common ambient law.
  have ep := MeasurableEmbedding.subtype_coe hp
  have eq := MeasurableEmbedding.subtype_coe hq
  ext A hA
  rw [Measure.map_apply hF hA, Measure.map_apply hG hA]
  have hFp : μp (F ⁻¹' A) = μ (Subtype.val '' (F ⁻¹' A)) := by
    rw [← hpm]
    exact (ep.map_apply μp (Subtype.val '' (F ⁻¹' A))).trans
      (congrArg μp (Set.preimage_image_eq _ Subtype.val_injective)) |>.symm
  have hGq : μq (G ⁻¹' A) = μ (Subtype.val '' (G ⁻¹' A)) := by
    rw [← hqm]
    exact (eq.map_apply μq (Subtype.val '' (G ⁻¹' A))).trans
      (congrArg μq (Set.preimage_image_eq _ Subtype.val_injective)) |>.symm
  rw [hFp, hGq]
  -- The conull-domain readouts agree pointwise outside one null event.
  apply measure_congr
  filter_upwards [hfullp, hfullq, heq] with x hx hy heq
  apply propext
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hz' : z = ⟨x, hx⟩ := Subtype.ext hzx
    subst z
    exact ⟨⟨x, hy⟩, (heq hx hy) ▸ hz, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    have hz' : z = ⟨x, hy⟩ := Subtype.ext hzx
    subst z
    exact ⟨⟨x, hx⟩, (heq hx hy).symm ▸ hz, rfl⟩

/-- `lm:SHE-MC`: average a bounded future readout against an independent past state,
with integrability of the readout, every inner section, and the outer average. -/
theorem integral_independent_readout {X Y : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (A B : MeasurableSpace X) (hA : A ≤ mX) (hB : B ≤ mX)
    (hind : ProbabilityTheory.Indep A B μ) (Z : X → Y) (hZ : Measurable[A] Z)
    (H : X × Y → ℝ) (hH : Measurable[B.prod inferInstance] H)
    (hb : ∃ C : ℝ, ∀ q, |H q| ≤ C) :
    Integrable (fun x => H (x, Z x)) μ ∧
    (∀ y, Integrable (fun x => H (x, y)) μ) ∧
    Integrable (fun y => ∫ x, H (x, y) ∂μ)
      (@Measure.map X Y mX inferInstance Z μ) ∧
    (∫ x, H (x, Z x) ∂μ) =
      ∫ y, ∫ x, H (x, y) ∂μ ∂(@Measure.map X Y mX inferInstance Z μ) := by
  -- Represent the past state by its deterministic ambient-measurable kernel.
  let : MeasurableSpace X := mX
  have hZm : Measurable[mX] Z := hZ.mono hA le_rfl
  let K := ProbabilityTheory.Kernel.deterministic Z hZm
  let P : ProbabilityMeasure Y := ⟨Measure.map Z μ, inferInstance⟩
  have hK (C : Set Y) (hC : MeasurableSet C) : Measurable[A] (fun x => K x C) := by
    simp only [K, ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _ hC]
    exact (measurable_const.indicator hC).comp hZ
  have hP (C : Set Y) (hC : MeasurableSet C) :
      (∫⁻ x, K x C ∂μ) = (P : Measure Y) C := by
    simp only [K, ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _ hC]
    change (∫⁻ x, (Z ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) =
      Measure.map Z μ C
    rw [lintegral_indicator (hZm hC), lintegral_one,
      Measure.restrict_apply_univ, Measure.map_apply hZm hC]
  -- Apply the independent-kernel calculation before swapping the integrals.
  have hindependent :=
    PathLaws.integral_independent_kernel μ A B hA hB hind K hK P hP H hH hb
  have hdiag := hindependent.2.1
  have heq := hindependent.2.2.2
  have hHm : Measurable[mX.prod inferInstance] H :=
    hH.mono (sup_le_sup (MeasurableSpace.comap_mono hB) le_rfl) le_rfl
  have hd (x : X) : (∫ y, H (x, y) ∂K x) = H (x, Z x) :=
    integral_dirac' _ _ (hHm.comp measurable_prodMk_left).stronglyMeasurable
  simp_rw [hd] at hdiag heq
  obtain ⟨C, hC⟩ := hb
  -- Boundedness gives integrability of every section and the product test.
  have hsection (y : Y) : Integrable (fun x => H (x, y)) μ :=
    ⟨(hHm.comp measurable_prodMk_right).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun x => hC (x, y)))⟩
  have hi : Integrable H (μ.prod (P : Measure Y)) :=
    ⟨hHm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩
  exact ⟨hdiag, hsection, hi.integral_prod_right,
    heq.trans (integral_integral_swap hi)⟩

/-- `SHE-kernel`: under a finite measure the event indicator is integrable and
its integral evaluates the physical law. -/
theorem readout_law_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → Y) (hF : Measurable F) (A : Set Y) (hA : MeasurableSet A) :
    Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) (F x)) μ ∧
    (Measure.map F μ).real A = ∫ x, A.indicator (fun _ => (1 : ℝ)) (F x) ∂μ := by
  -- The indicator is integrable under the finite pushforward and hence under μ.
  have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) (Measure.map F μ) :=
    (integrable_const _).indicator hA
  refine ⟨hi.comp_measurable hF, ?_⟩
  rw [← integral_indicator_one hA]
  exact integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable

end PathLaws
