module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Analysis.HeatMeasurable

/-!
# Measurability and adaptedness of superposition

Joint measurability and adaptedness for deterministic and random-density initial data (`lem:uniq`).
-/

public section

namespace GreensCDRP

open MeasureTheory

/-- The heat kernel composed with measurable maps is measurable. -/
private theorem heat_measurable_calib {β : Type*} {mβ : MeasurableSpace β}
    {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun y => heat (f y) (g y)) := by
  exact measurable_heat.comp (hf.prodMk hg)

/-- Joint measurability of `(ω, z) ↦ X₀ ω z` for any σ-algebra on `Ω` making `X₀` measurable. -/
private theorem measurable_continuousMap_eval_calib {Ω : Type*} {m : MeasurableSpace Ω}
    (X₀ : Ω → C(ℝ, ℝ)) (hX₀ : Measurable X₀) :
    Measurable (fun r : Ω × ℝ => X₀ r.1 r.2) := by
  have h : Measurable (Function.uncurry fun (z : ℝ) (ω : Ω) => X₀ ω z) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (X₀ ω).continuous)
      (fun z => (ContinuousMap.measurable_eval z).comp hX₀)
  exact h.comp measurable_swap

/-- Superposition against a deterministic s-finite measure is jointly measurable (`lem:uniq`). -/
theorem measurable_superposition {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) (β s : ℝ) (μ : Measure ℝ)
    [SFinite μ] :
    Measurable (fun q : Ω × Set.Ioi s × ℝ =>
      superposition (Z q.1) β s (q.2.1 : ℝ) q.2.2 q.2.1.2 μ) := by
  have hp : Measurable (fun r : (Ω × Set.Ioi s × ℝ) × ℝ =>
      (r.1.1, ((⟨(s, r.2, (r.1.2.1 : ℝ), r.1.2.2), le_of_lt r.1.2.1.2⟩ : ↥timeOrderedQuadruples), β))) := by
    refine measurable_fst.fst.prodMk (Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const)
    fun_prop
  have hF : Measurable (fun r : (Ω × Set.Ioi s × ℝ) × ℝ =>
      ENNReal.ofReal (heat ((r.1.2.1 : ℝ) - s) (r.1.2.2 - r.2) *
        Z r.1.1 (⟨(s, r.2, (r.1.2.1 : ℝ), r.1.2.2), le_of_lt r.1.2.1.2⟩, β))) := by
    refine ENNReal.measurable_ofReal.comp ((heat_measurable_calib ?_ ?_).mul
      ((measurable_continuousMap_orderedQuad_eval Z hZ).comp hp))
    · fun_prop
    · fun_prop
  exact hF.lintegral_prod_right'

/-- Superposition against a deterministic measure is adapted to any compatible filtration
(`lem:uniq`). -/
theorem measurable_superposition_of_isNoiseCompatible {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (β s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (μ : Measure ℝ) [SFinite μ] (t x : ℝ) (hst : s < t) :
    Measurable[G t hst.le] (fun ω => superposition (Z ω) β s t x hst μ) := by
  have hle := hG.2.2.1 t hst
  have hfst : Measurable[(G t hst.le).prod inferInstance,
      noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)]
      (fun r : Ω × ℝ => r.1) := measurable_fst.mono le_rfl hle
  have hsnd : Measurable[(G t hst.le).prod inferInstance, borel (ℝ × ℝ × ℝ)]
      (fun r : Ω × ℝ => (β, x, r.2)) :=
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd)).mono le_rfl
      BorelSpace.measurable_eq.ge
  have hZm : Measurable[(G t hst.le).prod inferInstance]
      (fun r : Ω × ℝ => Z r.1 (⟨(s, r.2, t, x), hst.le⟩, β)) :=
    (measurable_noiseSigma_rnField P W Z hZ s t hst).comp (hfst.prodMk hsnd)
  have hF : Measurable[(G t hst.le).prod inferInstance] (fun r : Ω × ℝ =>
      ENNReal.ofReal (heat (t - s) (x - r.2) * Z r.1 (⟨(s, r.2, t, x), hst.le⟩, β))) :=
    ENNReal.measurable_ofReal.comp
      ((heat_measurable_calib measurable_const (measurable_const.sub measurable_snd)).mul hZm)
  exact @Measurable.lintegral_prod_right' Ω ℝ (G t hst.le) _ μ _ _ hF

/-- Superposition against a random continuous density is jointly measurable (`lem:uniq`). -/
theorem measurable_superposition_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) (X₀ : Ω → C(ℝ, ℝ))
    (hX₀ : Measurable X₀) (β s : ℝ) :
    Measurable (fun q : Ω × Set.Ioi s × ℝ =>
      superposition (Z q.1) β s (q.2.1 : ℝ) q.2.2 q.2.1.2
        ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ q.1 z)))) := by
  have hp : Measurable (fun r : (Ω × Set.Ioi s × ℝ) × ℝ =>
      (r.1.1, ((⟨(s, r.2, (r.1.2.1 : ℝ), r.1.2.2), le_of_lt r.1.2.1.2⟩ : ↥timeOrderedQuadruples), β))) := by
    refine measurable_fst.fst.prodMk (Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const)
    fun_prop
  have hX : Measurable (fun r : (Ω × Set.Ioi s × ℝ) × ℝ => ENNReal.ofReal (X₀ r.1.1 r.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_continuousMap_eval_calib X₀ hX₀).comp
      (measurable_fst.fst.prodMk measurable_snd))
  have hF : Measurable (fun r : (Ω × Set.Ioi s × ℝ) × ℝ =>
      ENNReal.ofReal (heat ((r.1.2.1 : ℝ) - s) (r.1.2.2 - r.2) *
        Z r.1.1 (⟨(s, r.2, (r.1.2.1 : ℝ), r.1.2.2), le_of_lt r.1.2.1.2⟩, β))) := by
    refine ENNReal.measurable_ofReal.comp ((heat_measurable_calib ?_ ?_).mul
      ((measurable_continuousMap_orderedQuad_eval Z hZ).comp hp))
    · fun_prop
    · fun_prop
  have heq : (fun q : Ω × Set.Ioi s × ℝ =>
      superposition (Z q.1) β s (q.2.1 : ℝ) q.2.2 q.2.1.2
        ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ q.1 z)))) =
      fun q => ∫⁻ y, ENNReal.ofReal (X₀ q.1 y) *
        ENNReal.ofReal (heat ((q.2.1 : ℝ) - s) (q.2.2 - y) *
          Z q.1 (⟨(s, y, (q.2.1 : ℝ), q.2.2), le_of_lt q.2.1.2⟩, β)) := by
    funext q
    have hd : Measurable (fun z => ENNReal.ofReal (X₀ q.1 z)) :=
      ENNReal.measurable_ofReal.comp (X₀ q.1).continuous.measurable
    have hg : Measurable (fun y => ENNReal.ofReal (heat ((q.2.1 : ℝ) - s) (q.2.2 - y) *
        Z q.1 (⟨(s, y, (q.2.1 : ℝ), q.2.2), le_of_lt q.2.1.2⟩, β))) :=
      hF.comp (f := fun y : ℝ => (q, y)) measurable_prodMk_left
    exact lintegral_withDensity_eq_lintegral_mul _ hd hg
  rw [heq]
  exact (hX.mul hF).lintegral_prod_right'

/-- Superposition against an initial-time measurable continuous density is adapted (`lem:uniq`). -/
theorem measurable_superposition_withDensity_of_isNoiseCompatible {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (β s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (X₀ : Ω → C(ℝ, ℝ)) (hX₀ : Measurable[G s le_rfl] X₀) (t x : ℝ) (hst : s < t) :
    Measurable[G t hst.le] (fun ω => superposition (Z ω) β s t x hst
      ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))) := by
  have hle := hG.2.2.1 t hst
  have hX₀t : Measurable[G t hst.le] X₀ := hX₀.mono (hG.2.1 s t le_rfl hst.le) le_rfl
  have hfst : Measurable[(G t hst.le).prod inferInstance,
      noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)]
      (fun r : Ω × ℝ => r.1) := measurable_fst.mono le_rfl hle
  have hsnd : Measurable[(G t hst.le).prod inferInstance, borel (ℝ × ℝ × ℝ)]
      (fun r : Ω × ℝ => (β, x, r.2)) :=
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd)).mono le_rfl
      BorelSpace.measurable_eq.ge
  have hZm : Measurable[(G t hst.le).prod inferInstance]
      (fun r : Ω × ℝ => Z r.1 (⟨(s, r.2, t, x), hst.le⟩, β)) :=
    (measurable_noiseSigma_rnField P W Z hZ s t hst).comp (hfst.prodMk hsnd)
  have hF : Measurable[(G t hst.le).prod inferInstance] (fun r : Ω × ℝ =>
      ENNReal.ofReal (heat (t - s) (x - r.2) * Z r.1 (⟨(s, r.2, t, x), hst.le⟩, β))) :=
    ENNReal.measurable_ofReal.comp
      ((heat_measurable_calib measurable_const (measurable_const.sub measurable_snd)).mul hZm)
  have hX : Measurable[(G t hst.le).prod inferInstance]
      (fun r : Ω × ℝ => ENNReal.ofReal (X₀ r.1 r.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_continuousMap_eval_calib X₀ hX₀t)
  have heq : (fun ω => superposition (Z ω) β s t x hst
      ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))) =
      fun ω => ∫⁻ y, ENNReal.ofReal (X₀ ω y) *
        ENNReal.ofReal (heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β)) := by
    funext ω
    have hd : Measurable (fun z => ENNReal.ofReal (X₀ ω z)) :=
      ENNReal.measurable_ofReal.comp (X₀ ω).continuous.measurable
    have hg : Measurable (fun y =>
        ENNReal.ofReal (heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β))) := by
      refine ENNReal.measurable_ofReal.comp ((heat_measurable_calib measurable_const
        (measurable_const.sub measurable_id)).mul ?_)
      exact (measurable_field_initialPoint Z hZ.1 s t x β hst.le).comp
        (f := fun y : ℝ => (ω, y)) measurable_prodMk_left
    exact lintegral_withDensity_eq_lintegral_mul _ hd hg
  rw [heq]
  exact @Measurable.lintegral_prod_right' Ω ℝ (G t hst.le) _ volume _ _ (hX.mul hF)

end GreensCDRP

end
