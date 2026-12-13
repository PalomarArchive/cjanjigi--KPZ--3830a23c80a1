module

public import KPZHorizon.SHE.StaticInitialDataAdmissibility
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Mild.FieldMeasurable
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Measurable normalized SHE tuples for H `ZZf` and `thm:SHE_Buse_unique`. -/

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `ZZf` and `thm:SHE_Buse_unique`, with KH-E34: positive Borel static
densities have measurable continuous normalized evolutions on one event for
all positive times. Both literal Green integrals are integrable and positive. -/
theorem exists_normalized_she_tuple_of_mem_static_initial_data_class
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PathLaws.Queues.PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (g : Ω → Fin k → ℝ → KPZErgodicity.AppendixC.PositiveReal)
    (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      g ω i ∈ KPZErgodicity.staticInitialDataClass (lam i)) :
    ∃ U : Set.Ioi (0 : ℝ) → Ω → C(ℝ, Fin k → ℝ),
      (∀ t, AEMeasurable (U t) μ) ∧
      ∀ᵐ ω ∂μ, ∀ (t : Set.Ioi (0 : ℝ)) (y : ℝ) (i : Fin k),
        ∃ (h₀ : 0 < t.1) (hᵧ : 0 < t.1),
          let num := fun x : ℝ => (g ω i x : ℝ) *
            GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t.1, y), hᵧ⟩
          let den := fun x : ℝ => (g ω i x : ℝ) *
            GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t.1, 0), h₀⟩
          Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
            U t ω y i = (∫ x, num x) / (∫ x, den x) := by
  classical
  -- Intersect the static-class and universal solution events before any choices.
  have hall := hclass.and
    (GreensCDRP.she_solution_from_data_exists_general μ W hW Z hZ)
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let S := Nᶜ
  have hSm : MeasurableSet S := hNm.compl
  have hgood (ω : S) := not_not.mp (fun hn => ω.2 (hsub hn))
  have hex (ω : S) (i : Fin k) :=
    ((hgood ω).2 (fun x => (g ω.1 i x : ℝ))
      (she_initial_data_of_mem_static_initial_data_class ((hgood ω).1 i))
      β.1 β.2 0).exists
  -- Choose each continuous spacetime solution on this single full subset.
  let A (ω : S) (i : Fin k) : C(Set.Ioi (0 : ℝ) × ℝ, ℝ) :=
    Classical.choose (hex ω i)
  have hA (ω : S) (i : Fin k) (t : Set.Ioi (0 : ℝ)) (y : ℝ) :
      GreensCDRP.she_solution_value (Z ω.1) β.1 0 t.1 y t.2
        (fun x => (g ω.1 i x : ℝ)) (A ω i (t, y)) :=
    Classical.choose_spec (hex ω i) (t, y)
  -- Restrict to positive times and divide by the strictly positive zero value.
  let V (t : Set.Ioi (0 : ℝ)) (ω : S) : C(ℝ, Fin k → ℝ) :=
    ⟨fun y i => A ω i (t, y) / A ω i (t, 0), continuous_pi fun i =>
      ((A ω i).continuous.comp (continuous_const.prodMk continuous_id)).div_const _⟩
  have hformula (t : Set.Ioi (0 : ℝ)) (ω : S) (y : ℝ) (i : Fin k) :
      V t ω y i =
        (∫ x, (g ω.1 i x : ℝ) *
          GreensCDRP.sheGreen (Z ω.1) β.1 ⟨(0, x, t.1, y), t.2⟩) /
        (∫ x, (g ω.1 i x : ℝ) *
          GreensCDRP.sheGreen (Z ω.1) β.1 ⟨(0, x, t.1, 0), t.2⟩) := by
    simpa only [V, GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using
      congrArg₂ (· / ·) (hA ω i t y).2.2.2.2.2.2 (hA ω i t 0).2.2.2.2.2.2
  -- Jointly measurable Borel data and Green evaluations give measurable integrals.
  have hint (t : Set.Ioi (0 : ℝ)) (y : ℝ) (i : Fin k) :
      Measurable (fun ω : Ω => ∫ x, (g ω i x : ℝ) *
        GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t.1, y), t.2⟩) := by
    have hheat : Measurable (fun p : Ω × ℝ =>
        GreensCDRP.heat (t.1 - 0) (y - p.2)) :=
      GreensCDRP.measurable_heat.comp
        (measurable_const.prodMk (measurable_const.sub measurable_snd))
    have hfield := GreensCDRP.measurable_field_initialPoint Z hZ.1 0 t.1 y β.1 t.2.le
    have hm : Measurable (fun p : Ω × ℝ => (g p.1 i p.2 : ℝ) *
        GreensCDRP.sheGreen (Z p.1) β.1 ⟨(0, p.2, t.1, y), t.2⟩) :=
      (hg i).subtype_val.mul (hheat.mul hfield)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hVm (t : Set.Ioi (0 : ℝ)) : Measurable (V t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    apply Measurable.of_eval
    intro i
    have hm := ((hint t y i).div (hint t 0 i)).comp
      (f := fun ω : S => ω.1) measurable_subtype_coe
    convert hm using 1
    funext ω
    exact hformula t ω y i
  -- Extend each continuous-path random variable measurably to the ambient space.
  have hext (t : Set.Ioi (0 : ℝ)) :=
    (MeasurableEmbedding.subtype_coe hSm).exists_measurable_extend (hVm t)
      (fun _ => inferInstance : Ω → Nonempty C(ℝ, Fin k → ℝ))
  choose U hUm hUV using hext
  refine ⟨U, fun t => (hUm t).aemeasurable, ?_⟩
  have hS : ∀ᵐ ω ∂μ, ω ∈ S := by
    apply ae_iff.mpr
    change μ Sᶜ = 0
    simpa only [S, compl_compl] using hN
  filter_upwards [hS] with ω hω
  intro t y i
  let ωS : S := ⟨ω, hω⟩
  have heq : U t ω = V t ωS := congr_fun (hUV t) ωS
  -- The solution-value relation supplies both integrabilities and positive masses.
  have hnum := hA ωS i t y
  have hden := hA ωS i t 0
  refine ⟨t.2, t.2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hnum.2.2.2.1
  · simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hden.2.2.2.1
  · have hp := hnum.2.2.2.2.1
    rw [hnum.2.2.2.2.2.2] at hp
    simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hp
  · have hp := hden.2.2.2.2.1
    rw [hden.2.2.2.2.2.2] at hp
    simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hp
  · rw [heq]
    exact hformula t ωS y i

end KPZHorizon

end
