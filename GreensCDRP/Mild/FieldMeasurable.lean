module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# V6: joint measurability of a measurable random continuous field

Interface of helper item V6 (Run 035 plan, revision 2.1, §4.4). For a measurable
`Z : Ω → C(ℝ̄⁴_↑ × ℝ, ℝ)` (the first conjunct of the frozen `IsNormalizedGreenField`), the evaluation
`(ω, p) ↦ Z ω p` is jointly measurable. Consequences, in the forms the mild-equation items use:
* on `Ω × (s, ∞) × ℝ`, `(ω, t, x) ↦ Z ω ((s, y, t, x), β)`;
* on `Ω × (ℝ × ℝ)`, the same extended by `0` for `t ≤ s`;
* in `(ω, y)`, `(ω, y) ↦ Z ω ((s, y, t, x), β)`.
-/

@[expose] public section

namespace GreensCDRP

/-- A measurable random continuous field is jointly measurable in `(ω, p)`
(the joint-measurability input to `lem:uniq`, V6). -/
theorem measurable_continuousMap_orderedQuad_eval {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) :
    Measurable (fun q : Ω × (↥timeOrderedQuadruples × ℝ) => Z q.1 q.2) := by
  have h : Measurable (Function.uncurry fun (p : ↥timeOrderedQuadruples × ℝ) (ω : Ω) => Z ω p) :=
    MeasureTheory.measurable_uncurry_of_continuous_of_measurable (fun ω => (Z ω).continuous)
      (fun p => (ContinuousMap.measurable_eval p).comp hZ)
  exact h.comp measurable_swap

/-- Joint measurability for `lem:uniq` (V6) on `Ω × (s, ∞) × ℝ` of `(ω, t, x) ↦ Z ω ((s, y, t, x), β)`. -/
theorem measurable_field_Ioi {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) (s y β : ℝ) :
    Measurable (fun q : Ω × Set.Ioi s × ℝ =>
      Z q.1 (⟨(s, y, (q.2.1 : ℝ), q.2.2), le_of_lt q.2.1.2⟩, β)) := by
  have hp : Measurable (fun q : Ω × Set.Ioi s × ℝ =>
      ((⟨(s, y, (q.2.1 : ℝ), q.2.2), le_of_lt q.2.1.2⟩ : ↥timeOrderedQuadruples), β)) := by
    refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
    fun_prop
  exact (measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_fst.prodMk hp)

/-- V6 (`lem:uniq`). Joint measurability on `Ω × (ℝ × ℝ)` of `(ω, t, x) ↦ Z ω ((s, y, t, x), β)` for `t > s`,
extended by `0` for `t ≤ s`. -/
theorem measurable_field_dite {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) (s y β : ℝ) :
    Measurable (fun q : Ω × (ℝ × ℝ) =>
      if h : s < q.2.1 then Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β) else 0) := by
  have hp : Measurable (fun q : Ω × (ℝ × ℝ) =>
      ((⟨(s, y, max s q.2.1, q.2.2), le_max_left s q.2.1⟩ : ↥timeOrderedQuadruples), β)) := by
    refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
    fun_prop
  have hg := (measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_fst.prodMk hp)
  have hS : MeasurableSet {q : Ω × (ℝ × ℝ) | s < q.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  convert hg.indicator hS using 1
  funext q
  by_cases h : s < q.2.1
  · have hm : max s q.2.1 = q.2.1 := max_eq_right h.le
    simp only [Set.indicator, Set.mem_ofPred_eq, h, Function.comp_apply]
    simp only [hm, ↓reduceDIte, ↓reduceIte]
  · simp [Set.indicator, h]

/-- Joint measurability for `lem:uniq` (V6) in `(ω, y)` of `Z ω ((s, y, t, x), β)`. -/
theorem measurable_field_initialPoint {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : Measurable Z) (s t x β : ℝ) (h : s ≤ t) :
    Measurable (fun q : Ω × ℝ => Z q.1 (⟨(s, q.2, t, x), h⟩, β)) := by
  have hp : Measurable (fun q : Ω × ℝ => ((⟨(s, q.2, t, x), h⟩ : ↥timeOrderedQuadruples), β)) := by
    refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
    fun_prop
  exact (measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_fst.prodMk hp)

/-- The field at `(s, y, r, z)` for `r > s`, extended by `0`, is jointly measurable in
`(y, ω, r, z)` (`lem:uniq`). -/
theorem measurable_field_dite_initial {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZm : Measurable Z) (s β : ℝ) :
    Measurable (fun p : ℝ × (Ω × (ℝ × ℝ)) =>
      if h : s < p.2.2.1 then Z p.2.1 (⟨(s, p.1, p.2.2.1, p.2.2.2), h.le⟩, β) else 0) := by
  have hp : Measurable (fun p : ℝ × (Ω × (ℝ × ℝ)) =>
      ((⟨(s, p.1, max s p.2.2.1, p.2.2.2), le_max_left s p.2.2.1⟩ : ↥timeOrderedQuadruples), β)) := by
    refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
    fun_prop
  have hg := (measurable_continuousMap_orderedQuad_eval Z hZm).comp
    (f := fun p : ℝ × (Ω × (ℝ × ℝ)) =>
      (p.2.1, ((⟨(s, p.1, max s p.2.2.1, p.2.2.2), le_max_left s p.2.2.1⟩ : ↥timeOrderedQuadruples), β)))
    ((measurable_fst.comp measurable_snd).prodMk hp)
  have hS : MeasurableSet {p : ℝ × (Ω × (ℝ × ℝ)) | s < p.2.2.1} :=
    measurableSet_lt measurable_const (by fun_prop)
  convert hg.indicator hS using 1
  funext p
  by_cases h : s < p.2.2.1
  · have hm : max s p.2.2.1 = p.2.2.1 := max_eq_right h.le
    simp only [Set.indicator, Set.mem_ofPred_eq, h, Function.comp_apply]
    simp only [hm, ↓reduceDIte, ↓reduceIte]
  · simp [Set.indicator, h]

/-- The superposition integrands at `(t, x)`, as a family in the initial point `y`, are jointly
measurable (`lem:uniq`). -/
theorem measurable_integrand_family {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZm : Measurable Z) (s β t x : ℝ) :
    Measurable (Function.uncurry fun (y : ℝ) (q : Ω × (ℝ × ℝ)) =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) *
        (if h : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β)
        else 0)) := by
  have e : (Function.uncurry fun (y : ℝ) (q : Ω × (ℝ × ℝ)) =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) *
        (if h : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β)
        else 0)) =
      fun p : ℝ × (Ω × (ℝ × ℝ)) =>
        (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.2.1 * heat (t - p.2.2.1) (x - p.2.2.2) *
          (heat (p.2.2.1 - s) (p.2.2.2 - p.1) *
            (if h : s < p.2.2.1 then Z p.2.1 (⟨(s, p.1, p.2.2.1, p.2.2.2), h.le⟩, β) else 0)) := by
    funext ⟨y, q⟩
    by_cases h : s < q.2.1
    · simp only [Function.uncurry_apply_pair, h, ↓reduceDIte]
    · simp only [Function.uncurry_apply_pair, h, ↓reduceDIte, mul_zero]
  rw [e]
  exact (((Measurable.indicator measurable_const measurableSet_Ioo).comp
    (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => p.2.2.1) (by fun_prop)).mul
    (measurable_heat.comp (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => (t - p.2.2.1, x - p.2.2.2))
      (by fun_prop))).mul
    ((measurable_heat.comp (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => (p.2.2.1 - s, p.2.2.2 - p.1))
      (by fun_prop)).mul (measurable_field_dite_initial Z hZm s β))

end GreensCDRP

end
