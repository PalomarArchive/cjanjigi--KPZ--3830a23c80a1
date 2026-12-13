module

public import KPZErgodicity.General.Radon.FullSupportMetric
public import KPZErgodicity.Frozen.AppendixD.DRadon
public import PathLaws.Topology.CemeteryMetric

/-!
Normalization and the scaling quotient in `lem:quotient`. The first-integral
slice realizes the quotient topology and carries the complete pullback metric.
-/

@[expose] public section

noncomputable section

namespace KPZErgodicity.Measure

open MeasureTheory TopologicalSpace Topology
open scoped NNReal ENNReal CompactlySupported

/-- Full-support measures with the isolated cemetery state, in `sec:quotient`. -/
abbrev RadonCemetery := AppendixD.Radon

/-- The disjoint-union topology in `sec:quotient`. -/
noncomputable abbrev radonTopology : TopologicalSpace RadonCemetery := AppendixD.radonTopology

/-- The cemetery distance in `sec:quotient`. -/
noncomputable abbrev dRadonCemetery (φ : QuotientTestFamily) := AppendixD.dRadonCemetery φ

/-- Positive finite measure scaling in `sec:quotient`. -/
abbrev measureScalingSetoid := AppendixD.measureScalingSetoid

/-- Scaling on the cemetery extension, in `sec:quotient`. -/
abbrev radonScaling := AppendixD.radonScaling

/-- Scaling preserves the cemetery component, in `sec:quotient`. -/
abbrev radonScalingSetoid := AppendixD.radonScalingSetoid

/-- The scaling quotient in `lem:quotient`. -/
abbrev RadonQuotient := AppendixD.RadonQuotient

/-- The quotient projection in `lem:quotient`. -/
abbrev quotientProjection := AppendixD.quotientProjection

/-- The scaling quotient topology in `lem:quotient`. -/
noncomputable abbrev radonQuotientTopology : TopologicalSpace RadonQuotient :=
  AppendixD.radonQuotientTopology

/-- Pullback of the cemetery distance, in `dRadon`. -/
noncomputable abbrev dRadon (φ : QuotientTestFamily) (Y : Set RadonCemetery)
    (f : @Homeomorph RadonQuotient Y radonQuotientTopology
      (TopologicalSpace.induced Subtype.val radonTopology)) (x y : RadonQuotient) : ℝ :=
  AppendixD.dRadon φ Y f x y

/-- The first normalization coordinate is positive, in `lem:quotient`. -/
theorem first_testIntegral_pos (φ : QuotientTestFamily) (μ : FullSupportMeasure) :
    0 < (testIntegral μ.1 (φ.1 0)).1 :=
  (full_support_test_iff φ μ.1).mp μ.2 0

/-- Positive scaling preserves full support, in `lem:quotient`. -/
noncomputable def scaleFullSupport (c : ℝ≥0) (hc : 0 < c)
    (μ : FullSupportMeasure) : FullSupportMeasure := by
  letI : IsFiniteMeasureOnCompacts μ.1.1 := μ.1.2
  let ν : PositiveRadonMeasure := ⟨c • μ.1.1, inferInstance⟩
  refine ⟨ν, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  have hp := (Measure.mem_support_iff_forall x).mp
    (show x ∈ μ.1.1.support by rw [μ.2]; exact Set.mem_univ x) U hU
  change 0 < (c : ℝ≥0∞) * μ.1.1 U
  exact ENNReal.mul_pos (ne_of_gt (ENNReal.coe_pos.mpr hc)) (ne_of_gt hp)

private theorem scale_integral (c : ℝ≥0) (hc : 0 < c)
    (μ : FullSupportMeasure) (ψ : C_c(ℝ, ℝ)) :
    (testIntegral (scaleFullSupport c hc μ).1 ψ).1 =
      (c : ℝ) * (testIntegral μ.1 ψ).1 := by
  change (∫ x, ψ x ∂(c • μ.1.1)) = _
  rw [integral_smul_nnreal_measure]
  rfl

/-- The normalized measure component, in `lem:quotient`. -/
noncomputable def normalizeMeasure (φ : QuotientTestFamily) (μ : FullSupportMeasure) : FullSupportMeasure :=
  scaleFullSupport (Real.toNNReal ((testIntegral μ.1 (φ.1 0)).1⁻¹))
    (Real.toNNReal_pos.mpr (inv_pos.mpr (first_testIntegral_pos φ μ))) μ

/-- Division by the first test integral, fixing the cemetery, in `lem:quotient`. -/
noncomputable def normalizeRadon (φ : QuotientTestFamily) : RadonCemetery → RadonCemetery
  | Sum.inl μ => Sum.inl (normalizeMeasure φ μ)
  | Sum.inr u => Sum.inr u

private theorem normalized_integral (φ : QuotientTestFamily) (μ : FullSupportMeasure)
    (ψ : C_c(ℝ, ℝ)) :
    (testIntegral (normalizeMeasure φ μ).1 ψ).1 =
      (testIntegral μ.1 ψ).1 / (testIntegral μ.1 (φ.1 0)).1 := by
  change (∫ x, ψ x ∂((Real.toNNReal ((testIntegral μ.1 (φ.1 0)).1⁻¹)) • μ.1.1)) = _
  rw [integral_smul_nnreal_measure]
  simpa only [← (testIntegral μ.1 ψ).2.2, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_pos.mpr (first_testIntegral_pos φ μ)).le] using
    (div_eq_inv_mul (testIntegral μ.1 ψ).1 (testIntegral μ.1 (φ.1 0)).1).symm

/-- The normalized slice in `lem:quotient`: first test integral one,
together with the cemetery state. -/
def normalizedSlice (φ : QuotientTestFamily) : Set RadonCemetery :=
  {x | match x with
    | Sum.inl μ => (testIntegral μ.1 (φ.1 0)).1 = 1
    | Sum.inr _ => True}

/-- Normalization lands in the slice of `lem:quotient`. -/
theorem normalizeRadon_mem_slice (φ : QuotientTestFamily) (x : RadonCemetery) :
    normalizeRadon φ x ∈ normalizedSlice φ := by
  cases x with
  | inl μ =>
    change (testIntegral (normalizeMeasure φ μ).1 (φ.1 0)).1 = 1
    rw [normalized_integral, div_self (first_testIntegral_pos φ μ).ne']
  | inr _ => trivial

/-- Normalization fixes every point of the slice in `lem:quotient`. -/
theorem normalizeRadon_eq_self (φ : QuotientTestFamily) {x : RadonCemetery}
    (hx : x ∈ normalizedSlice φ) : normalizeRadon φ x = x := by
  cases x with
  | inl μ =>
    apply congrArg Sum.inl
    apply Subtype.ext
    apply φ.measure_eq
    intro j
    rw [normalized_integral, show (testIntegral μ.1 (φ.1 0)).1 = 1 from hx, div_one]
  | inr _ => rfl

/-- The first-integral slice is pointwise the old fixed-point slice, for `lem:quotient`. -/
theorem mem_normalizedSlice_iff (φ : QuotientTestFamily) (x : RadonCemetery) :
    x ∈ normalizedSlice φ ↔ normalizeRadon φ x = x := by
  refine ⟨normalizeRadon_eq_self φ, fun hx => ?_⟩
  exact hx ▸ normalizeRadon_mem_slice φ x

local instance : TopologicalSpace FullSupportMeasure := fullSupportTopology
local instance : TopologicalSpace RadonCemetery := radonTopology

private theorem continuous_coordinate (ψ : C_c(ℝ, ℝ)) :
    Continuous (fun μ : FullSupportMeasure => (testIntegral μ.1 ψ).1) := by
  have h : Continuous[vagueTopology, _] (fun μ : PositiveRadonMeasure => (testIntegral μ ψ).1) :=
    continuous_iInf_dom (i := ψ) continuous_induced_dom
  let : TopologicalSpace PositiveRadonMeasure := vagueTopology
  exact h.comp (continuous_induced_dom (f := (Subtype.val : FullSupportMeasure → PositiveRadonMeasure)))

/-- The normalized slice is closed in the cemetery extension, for `lem:quotient`. -/
theorem normalizedSlice_isClosed (φ : QuotientTestFamily) : IsClosed (normalizedSlice φ) := by
  apply isClosed_sum_iff.mpr
  exact ⟨isClosed_eq (continuous_coordinate (φ.1 0)) continuous_const, isClosed_univ⟩

private theorem normalization_continuous (φ : QuotientTestFamily) :
    Continuous (normalizeMeasure φ) := by
  apply continuous_induced_rng.mpr
  apply continuous_iInf_rng.mpr
  intro ψ
  apply continuous_induced_rng.mpr
  change Continuous (fun μ => (testIntegral (normalizeMeasure φ μ).1 ψ).1)
  simp only [normalized_integral]
  exact (continuous_coordinate ψ).div (continuous_coordinate (φ.1 0))
    (fun μ => (first_testIntegral_pos φ μ).ne')

private theorem normalization_fibers (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) :
    normalizeMeasure φ μ = normalizeMeasure φ ν ↔
      measureScalingSetoid.r μ.1.1 ν.1.1 := by
  constructor
  · intro h
    let c := Real.toNNReal ((testIntegral μ.1 (φ.1 0)).1 /
      (testIntegral ν.1 (φ.1 0)).1)
    have hc : 0 < c := Real.toNNReal_pos.mpr (div_pos (first_testIntegral_pos φ μ) (first_testIntegral_pos φ ν))
    have hcoord (j : ℕ) := congrArg
      (fun η : FullSupportMeasure => (testIntegral η.1 (φ.1 j)).1) h
    have heq : μ.1 = (scaleFullSupport c hc ν).1 := by
      apply φ.measure_eq
      intro j
      rw [scale_integral]
      have hcval : (c : ℝ) = (testIntegral μ.1 (φ.1 0)).1 /
          (testIntegral ν.1 (φ.1 0)).1 :=
        Real.coe_toNNReal _ (div_pos (first_testIntegral_pos φ μ) (first_testIntegral_pos φ ν)).le
      rw [hcval]
      have hj := hcoord j
      rw [normalized_integral, normalized_integral] at hj
      have hh := (div_eq_div_iff (first_testIntegral_pos φ μ).ne' (first_testIntegral_pos φ ν).ne').mp hj
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (first_testIntegral_pos φ ν).ne').mpr
      simpa only [mul_comm] using hh
    exact ⟨c, hc, congrArg Subtype.val heq⟩
  · rintro ⟨c, hc, h⟩
    have heq : μ = scaleFullSupport c hc ν := Subtype.ext (Subtype.ext h)
    apply Subtype.ext
    apply φ.measure_eq
    intro j
    rw [normalized_integral, normalized_integral, heq, scale_integral, scale_integral]
    exact mul_div_mul_left _ _ (NNReal.coe_ne_zero.mpr hc.ne')

/-- Normalization is continuous, idempotent, and has precisely the scaling fibers,
for `lem:quotient`. -/
theorem radon_normalization (φ : QuotientTestFamily) :
    Continuous (normalizeRadon φ) ∧
    (∀ x, normalizeRadon φ (normalizeRadon φ x) = normalizeRadon φ x) ∧
    ∀ x y, normalizeRadon φ x = normalizeRadon φ y ↔ radonScaling x y := by
  -- Coordinate ratios give continuity on the measure component; the cemetery is isolated.
  have hc : Continuous (normalizeRadon φ) := by
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_inl.comp (normalization_continuous φ)
    · exact continuous_inr
  refine ⟨hc, ?_, ?_⟩
  · intro x
    exact normalizeRadon_eq_self φ (normalizeRadon_mem_slice φ x)
  · rintro (μ | u) (ν | v)
    · exact Sum.inl_injective.eq_iff.trans (normalization_fibers φ μ ν)
    · exact iff_of_false (by intro h; cases h) id
    · exact iff_of_false (by intro h; cases h) id
    · exact ⟨fun _ => trivial, fun _ => congrArg Sum.inr (Subsingleton.elim u v)⟩

/-- Normalization with values in the named slice of `lem:quotient`. -/
def normalizeToSlice (φ : QuotientTestFamily) (x : RadonCemetery) : normalizedSlice φ :=
  ⟨normalizeRadon φ x, normalizeRadon_mem_slice φ x⟩

/-- The normalization map into the slice is continuous, for `lem:quotient`. -/
theorem continuous_normalizeToSlice (φ : QuotientTestFamily) : Continuous (normalizeToSlice φ) :=
  (radon_normalization φ).1.subtype_mk _

/-- Descending normalization identifies exactly the scaling classes in `lem:quotient`. -/
def normalizationEquiv (φ : QuotientTestFamily) : RadonQuotient ≃ normalizedSlice φ where
  toFun := Quotient.lift (normalizeToSlice φ) (fun x y h =>
    Subtype.ext ((radon_normalization φ).2.2 x y |>.mpr h))
  invFun := fun y => quotientProjection y.1
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    exact ((radon_normalization φ).2.2 _ _).mp ((radon_normalization φ).2.1 x)
  right_inv := fun y => Subtype.ext (normalizeRadon_eq_self φ y.2)

/-- The full-support metric extends to the cemetery, in `sec:quotient`. -/
theorem radon_cemetery_complete_metric (φ : QuotientTestFamily) :
    CompleteMetricFor RadonCemetery radonTopology (dRadonCemetery φ) := by
  obtain ⟨hbound, M, hdist, htop, hcomplete, hsep⟩ := full_support_complete_metric φ
  obtain ⟨C, hC, hCtop, hCcomplete, hCsep⟩ :=
    @PathLaws.cemetery_complete_metric FullSupportMeasure M hcomplete hsep (fun μ ν => by rw [hdist]; exact hbound μ ν)
  refine ⟨C, ?_, ?_, hCcomplete, hCsep⟩
  · rintro (μ | u) (ν | v)
    · exact (hC _ _).trans (hdist μ ν)
    · exact hC _ _
    · exact hC _ _
    · exact hC _ _
  · rw [hCtop]
    change TopologicalSpace.coinduced Sum.inl M.toUniformSpace.toTopologicalSpace ⊔
      TopologicalSpace.coinduced Sum.inr (inferInstance : TopologicalSpace Unit) = _
    rw [htop]
    rfl

local instance : TopologicalSpace RadonQuotient := radonQuotientTopology

/-- Normalization descends continuously to scaling classes, as in `lem:quotient`. -/
theorem continuous_normalizationEquiv (φ : QuotientTestFamily) :
    Continuous (normalizationEquiv φ) :=
  (continuous_normalizeToSlice φ).quotient_lift _

/-- Closed-set reflection for normalization follows the sequential argument of
`lem:quotient`, using that normalization is the identity on the slice. -/
theorem normalizeToSlice_isQuotientMap (φ : QuotientTestFamily) :
    IsQuotientMap (normalizeToSlice φ) := by
  -- The compatible complete metric makes the slice sequential.
  obtain ⟨C, _, htop, _, _⟩ := radon_cemetery_complete_metric φ
  let : MetricSpace RadonCemetery := C.replaceTopology htop.symm
  have hsurj : Function.Surjective (normalizeToSlice φ) := by
    intro y
    exact ⟨y.1, Subtype.ext (normalizeRadon_eq_self φ y.2)⟩
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨hsurj, fun A => ⟨fun hA => hA.preimage (continuous_normalizeToSlice φ), ?_⟩⟩
  intro hpre
  -- A convergent sequence in A is also a sequence in the closed preimage.
  apply IsSeqClosed.isClosed
  intro y z hy hz
  have hmem : ∀ n, (y n).1 ∈ normalizeToSlice φ ⁻¹' A := by
    intro n
    change normalizeToSlice φ (y n).1 ∈ A
    have hid : normalizeToSlice φ (y n).1 = y n :=
      Subtype.ext (normalizeRadon_eq_self φ (y n).2)
    rw [hid]
    exact hy n
  have hzpre : z.1 ∈ normalizeToSlice φ ⁻¹' A :=
    hpre.mem_of_tendsto (continuous_subtype_val.tendsto z |>.comp hz)
      (Filter.Eventually.of_forall hmem)
  -- Closedness gives the limit in the preimage; identity on the slice puts it in A.
  change normalizeToSlice φ z.1 ∈ A at hzpre
  have hid : normalizeToSlice φ z.1 = z := Subtype.ext (normalizeRadon_eq_self φ z.2)
  rwa [hid] at hzpre

/-- The descended normalization is a homeomorphism by the quotient-map property,
as in `lem:quotient`. -/
def normalizationHomeomorph (φ : QuotientTestFamily) : RadonQuotient ≃ₜ normalizedSlice φ :=
  (normalizationEquiv φ).toHomeomorph (by
    have hquot : IsQuotientMap (normalizationEquiv φ) :=
      IsQuotientMap.of_comp (f := quotientProjection) continuous_coinduced_rng
        (continuous_normalizationEquiv φ) (show IsQuotientMap ((normalizationEquiv φ) ∘ quotientProjection) from
          normalizeToSlice_isQuotientMap φ)
    intro A
    exact hquot.isCoinducing.isOpen_preimage)

/-- The representative formula for the homeomorphism in `lem:quotient`. -/
theorem normalizationHomeomorph_apply (φ : QuotientTestFamily) (x : RadonCemetery) :
    (normalizationHomeomorph φ (quotientProjection x)).1 = normalizeRadon φ x := rfl

/-- The scaling quotient is a closed normalized slice with the complete pullback
metric, in `lem:quotient` and `dRadon`. -/
theorem quotient_polish_and_pullback_metric (φ : QuotientTestFamily) :
    @PolishSpace RadonQuotient radonQuotientTopology ∧
    ∃ Y : Set RadonCemetery, @IsClosed RadonCemetery radonTopology Y ∧
      ∃ f : @Homeomorph RadonQuotient Y radonQuotientTopology
          (TopologicalSpace.induced Subtype.val radonTopology),
        ∃ M : MetricSpace RadonQuotient,
          (∀ x y, @dist _ M.toDist x y = dRadon φ Y f x y) ∧
          @CompleteSpace _ M.toUniformSpace ∧
          @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
          M.toUniformSpace.toTopologicalSpace = radonQuotientTopology := by
  obtain ⟨C, hdist, htop, hcomplete, hsep⟩ := radon_cemetery_complete_metric φ
  let C' : MetricSpace RadonCemetery := C.replaceTopology htop.symm
  let : MetricSpace RadonCemetery := C'
  have hCeq : C' = C := MetricSpace.replaceTopology_eq C htop.symm
  let : @CompleteSpace RadonCemetery C'.toUniformSpace := by rw [hCeq]; exact hcomplete
  have hs : @SeparableSpace RadonCemetery radonTopology := htop ▸ hsep
  let : SeparableSpace RadonCemetery := hs
  -- The sequential quotient-map argument identifies the named closed slice.
  let Y : Set RadonCemetery := normalizedSlice φ
  have hY : IsClosed Y := normalizedSlice_isClosed φ
  let e' : RadonQuotient ≃ₜ Y := normalizationHomeomorph φ
  let : CompleteSpace Y := hY.completeSpace_coe
  -- Restrict the complete metric to the closed slice, then pull it back by the homeomorphism.
  let f : RadonQuotient → Y := e'
  have hf : Function.Injective f := e'.injective
  have hfs : Function.Surjective f := e'.surjective
  let Q : MetricSpace RadonQuotient := MetricSpace.induced f hf inferInstance
  have hQtop : Q.toUniformSpace.toTopologicalSpace = radonQuotientTopology :=
    e'.isEmbedding.eq_induced.symm
  have hQcomplete : @CompleteSpace RadonQuotient Q.toUniformSpace := by
    let : MetricSpace RadonQuotient := Q
    exact (IsUniformInducing.completeSpace_congr (f := f) ⟨rfl⟩ hfs).mpr
      inferInstance
  have hQsep : @SeparableSpace RadonQuotient Q.toUniformSpace.toTopologicalSpace := by
    let : MetricSpace RadonQuotient := Q
    let : TopologicalSpace RadonQuotient := Q.toUniformSpace.toTopologicalSpace
    exact (show IsEmbedding f from ⟨⟨rfl⟩, hf⟩).separableSpace
  have hpolish : @PolishSpace RadonQuotient radonQuotientTopology := by
    rw [← hQtop]
    let : MetricSpace RadonQuotient := Q
    let : CompleteSpace RadonQuotient := hQcomplete
    have : @SeparableSpace RadonQuotient Q.toUniformSpace.toTopologicalSpace := hQsep
    infer_instance
  refine ⟨hpolish, Y, hY, e', Q, ?_, hQcomplete, hQsep, hQtop⟩
  intro x y
  exact hdist (e' x).1 (e' y).1

end KPZErgodicity.Measure
