module

public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.Frozen.SHE.SheGreen
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedSheBoundary
public import Mathlib.MeasureTheory.Integral.Prod

/-! Continuous normalized SHE readouts for H `873` and KH-E54. -/

@[expose] public section

open MeasureTheory
open PathLaws.Queues

namespace KPZHorizon

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

/-- H `873`: the total finite evaluation operator uses real Bochner integrals and
real division. Its agreement with physical solutions is asserted only on the
admissible full event below. -/
noncomputable def normalizedSheFiniteEvaluation {k n : ℕ} (t : ℝ) (ht : 0 < t)
    (y : Fin n → ℝ)
    (p : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × C(ℝ, Fin k → ℝ)) :
    Fin k → Fin n → ℝ :=
  fun i j => (∫ x : ℝ, p.1 ⟨(0, x, t, y j), ht⟩ * p.2 x i) /
    (∫ x : ℝ, p.1 ⟨(0, x, t, 0), ht⟩ * p.2 x i)

private theorem measurable_she_integral {k : ℕ} (t : ℝ) (ht : 0 < t)
    (y : ℝ) (i : Fin k) :
    Measurable (fun p : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) ×
      C(ℝ, Fin k → ℝ) => ∫ x : ℝ, p.1 ⟨(0, x, t, y), ht⟩ * p.2 x i) := by
  have hc : Continuous (fun q :
      (C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × C(ℝ, Fin k → ℝ)) × ℝ =>
      q.1.1 ⟨(0, q.2, t, y), ht⟩ * q.1.2 q.2 i) := by
    fun_prop
  exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- H `873`, KH-E54: finite normalized evaluations are measurable even away from
admissible data, with the total conventions for real integrals and division. -/
theorem measurable_normalizedSheFiniteEvaluation {k n : ℕ}
    (t : ℝ) (ht : 0 < t) (y : Fin n → ℝ) :
    Measurable (normalizedSheFiniteEvaluation (k := k) t ht y) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_she_integral t ht (y j) i).div
    (measurable_she_integral t ht 0 i)

/-- H `873`: every normalized witness is the quotient of the two literal
superposition integrals, with integrability and a strictly positive denominator. -/
theorem normalized_she_boundary_integral_formula {k : ℕ}
    (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature)
    (t : ℝ) (ht : 0 < t) (f V : C(ℝ, Fin k → ℝ))
    (hV : is_normalized_she_boundary z β t ht f V) :
    (∀ (i : Fin k) (y : ℝ), Integrable
      (fun x => GreensCDRP.greenFunction z β.1 0 x t y ht * f x i)) ∧
    (∀ i : Fin k,
      0 < ∫ x : ℝ, GreensCDRP.greenFunction z β.1 0 x t 0 ht * f x i) ∧
    (∀ (y : ℝ) (i : Fin k), V y i =
      (∫ x : ℝ, GreensCDRP.greenFunction z β.1 0 x t y ht * f x i) /
      (∫ x : ℝ, GreensCDRP.greenFunction z β.1 0 x t 0 ht * f x i)) := by
  obtain ⟨A, hA, hpos, hVA⟩ := hV
  refine ⟨fun i y => (hA i y).2.2.2.1, ?_, ?_⟩
  · intro i
    rw [← (hA i 0).2.2.2.2.2.2]
    exact hpos i
  · intro y i
    rw [hVA y i, (hA i y).2.2.2.2.2.2, (hA i 0).2.2.2.2.2.2]

/-- H `873`: two normalized witnesses have identical paths, since the
solution-value relation fixes their unnormalized values. -/
theorem normalized_she_boundary_unique {k : ℕ}
    (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature)
    (t : ℝ) (ht : 0 < t) (f U V : C(ℝ, Fin k → ℝ))
    (hU : is_normalized_she_boundary z β t ht f U)
    (hV : is_normalized_she_boundary z β t ht f V) : U = V := by
  obtain ⟨A, hA, _, hUA⟩ := hU
  obtain ⟨B, hB, _, hVB⟩ := hV
  have hab (y : ℝ) (i : Fin k) : A y i = B y i :=
    (hA i y).2.2.2.2.2.1.trans (hB i y).2.2.2.2.2.1.symm
  ext y i
  rw [hUA y i, hVB y i, hab y i, hab 0 i]

/-- H `873`, KH-E54: measurable admissible random profiles have a measurable
continuous normalized SHE realization on one measurable full subset. No
independence premise is needed. The positive literal denominators and integral
formulas also identify all finite evaluations with the total operator. -/
theorem exists_normalized_she_boundary_readout {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) {k : ℕ}
    (f : Ω → C(ℝ, Fin k → ℝ)) (hf : Measurable f)
    (hdata : ∀ᵐ ω ∂P, ∀ i : Fin k,
      GreensCDRP.she_initial_data (fun x => f ω x i))
    (β : PositiveTemperature) (t : ℝ) (ht : 0 < t) :
    ∃ S : Set Ω, MeasurableSet S ∧ P Sᶜ = 0 ∧
      ∃ V : S → C(ℝ, Fin k → ℝ), Measurable V ∧
        (∀ ω : S, is_normalized_she_boundary (Z ω.1) β t ht (f ω.1) (V ω)) ∧
        (∀ (ω : S) (i : Fin k) (y : ℝ),
          Integrable (fun x => GreensCDRP.greenFunction (Z ω.1) β.1 0 x t y ht *
            f ω.1 x i)) ∧
        (∀ (ω : S) (i : Fin k),
          0 < ∫ x : ℝ, GreensCDRP.greenFunction (Z ω.1) β.1 0 x t 0 ht * f ω.1 x i) ∧
        (∀ (ω : S) (y : ℝ) (i : Fin k),
          V ω y i =
            (∫ x : ℝ, GreensCDRP.greenFunction (Z ω.1) β.1 0 x t y ht * f ω.1 x i) /
            (∫ x : ℝ, GreensCDRP.greenFunction (Z ω.1) β.1 0 x t 0 ht * f ω.1 x i)) ∧
        (∀ (n : ℕ) (y : Fin n → ℝ) (ω : S),
          (fun i j => V ω (y j) i) =
            normalizedSheFiniteEvaluation t ht y (GreensCDRP.sheGreen (Z ω.1) β.1, f ω.1)) := by
  classical
  -- Take a measurable null hull of the bad set; completeness is unnecessary.
  have hall := hdata.and (GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ)
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let S := Nᶜ
  have hgood (ω : S) := not_not.mp (fun hn => ω.2 (hsub hn))
  -- Restrict each common-event solution to the fixed positive time.
  have hex (ω : S) (i : Fin k) :=
    ((hgood ω).2 (fun x => f ω.1 x i) ((hgood ω).1 i) β.1 β.2 0).exists
  let U (ω : S) (i : Fin k) : C(Set.Ioi (0 : ℝ) × ℝ, ℝ) :=
    Classical.choose (hex ω i)
  have hU (ω : S) (i : Fin k) (y : ℝ) :
      GreensCDRP.she_solution_value (Z ω.1) β.1 0 t y ht
        (fun x => f ω.1 x i) (U ω i (⟨t, ht⟩, y)) :=
    Classical.choose_spec (hex ω i) (⟨t, ht⟩, y)
  let A (ω : S) : C(ℝ, Fin k → ℝ) :=
    ⟨fun y i => U ω i (⟨t, ht⟩, y), continuous_pi fun i =>
      (U ω i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hpos (ω : S) (i : Fin k) : 0 < A ω 0 i := (hU ω i 0).2.2.2.2.1
  let V (ω : S) : C(ℝ, Fin k → ℝ) :=
    ⟨fun y i => A ω y i / A ω 0 i, continuous_pi fun i =>
      ((continuous_apply i).comp (A ω).continuous).div_const _⟩
  have hformula (ω : S) (y : ℝ) (i : Fin k) :
      V ω y i =
        (∫ x : ℝ, GreensCDRP.greenFunction (Z ω.1) β.1 0 x t y ht * f ω.1 x i) /
        (∫ x : ℝ, GreensCDRP.greenFunction (Z ω.1) β.1 0 x t 0 ht * f ω.1 x i) := by
    exact congrArg₂ (· / ·) (hU ω i y).2.2.2.2.2.2 (hU ω i 0).2.2.2.2.2.2
  -- Evaluation measurability follows from the literal parameterized integrals.
  have hgreen : Measurable (fun ω : S => GreensCDRP.sheGreen (Z ω.1) β.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun ω : S => GreensCDRP.heat (p.1.2.2.1 - p.1.1)
      (p.1.2.2.2 - p.1.2.1) * Z ω.1 (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β.1))
    exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp
      (hZ.1.comp measurable_subtype_coe))
  have hpair := hgreen.prodMk (hf.comp measurable_subtype_coe)
  have hVm : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    apply Measurable.of_eval
    intro i
    have hm := ((measurable_she_integral t ht y i).div
      (measurable_she_integral t ht 0 i)).comp hpair
    convert hm using 1
    funext ω
    exact hformula ω y i
  refine ⟨S, hNm.compl, ?_, V, hVm, ?_, ?_, ?_, hformula, ?_⟩
  · simpa only [S, compl_compl] using hN
  · intro ω
    exact ⟨A ω, fun i y => hU ω i y, hpos ω, fun _ _ => rfl⟩
  · intro ω i y
    exact (hU ω i y).2.2.2.1
  · intro ω i
    rw [← (hU ω i 0).2.2.2.2.2.2]
    exact hpos ω i
  · intro n y ω
    funext i j
    exact hformula ω (y j) i

end KPZHorizon

end
