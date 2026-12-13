module

public import KPZErgodicity.Main.Shape.CghOcyUnitTemperature
public import PathLaws.Polymer.OCY.EnsembleAux
public import PathLaws.Brownian.TwoSided
public import PathLaws.LastPassage.BrownianChamberDoobScaling

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open PathLaws PathLaws.Polymer.OCY PathLaws.Polymer.SemiDiscrete

namespace KPZErgodicity

/-- The finite reversed-input law in the OCY input construction.
The independent input rows follow H `OCYpart`; the Brownian vector input and
row reversal follow O’Connell `gmy` and `dp`. The dilation convention is H
`lem:pQscaling`. -/
theorem cgh_finite_ocy_input_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℤ → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ j, Measurable (B j))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P)
    (hind : iIndepFun B P) (γ : InverseTemperature) (m : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    Measurable (fun ω => reversedRows m
      (fun r => unitTemperatureRows (fun j => B j ω) γ (r + 1))) ∧
    P.map (fun ω => reversedRows m
      (fun r => unitTemperatureRows (fun j => B j ω) γ (r + 1))) =
      brownianInputLaw m W := by
  let a : ℝ≥0 := ⟨γ.1, le_of_lt γ.2⟩
  have ha : 0 < a := by exact_mod_cast γ.2
  let R : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun b =>
    ⟨fun t => b t, by fun_prop⟩
  let S : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun b =>
    brownianWienerScale (a ^ 2)⁻¹ (R b)
  -- The restriction and the Brownian scaling are measurable by evaluation.
  have hR : Measurable R := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ContinuousMap.measurable_eval (t : ℝ)
  have hS : Measurable S := (measurable_brownianWienerScale _).comp hR
  let k : Fin (m + 1) → ℤ := fun i => (m : ℤ) - i.1
  have hk : Function.Injective k := by
    intro i j hij
    apply Fin.ext
    dsimp [k] at hij
    omega
  let X : Fin (m + 1) → Ω → C(ℝ≥0, ℝ) := fun i => S ∘ B (k i)
  have hX : ∀ i, Measurable (X i) := fun i => hS.comp (hBmeas (k i))
  -- Positive Brownian halves remain Brownian at inverse-square time scale;
  -- push the scaled process to continuous-path space and identify its law
  -- with W by uniqueness.
  have hlaw (i : Fin (m + 1)) : P.map (X i) = (W : Measure C(ℝ≥0, ℝ)) := by
    have hc : (a ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (ne_of_gt ha))
    have hb : IsBrownianReal (fun t ω => X i ω t) P := by
      exact (hB (k i)).1.smul hc
    let V : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P.map (X i), inferInstance⟩
    have hv : IsBrownianReal (fun t w => w t) (V : Measure C(ℝ≥0, ℝ)) :=
      brownian_continuousPath_map P (X i) hb
    exact congrArg (fun μ : ProbabilityMeasure C(ℝ≥0, ℝ) =>
      (μ : Measure C(ℝ≥0, ℝ))) (Provider.brownian_coordinate_law_eq V W hv hW)
  -- Each reversed row is exactly the scaled restriction of its selected row.
  have heq : (fun ω => reversedRows m
      (fun r => unitTemperatureRows (fun j => B j ω) γ (r + 1))) =
      (fun ω i => X i ω) := by
    funext ω i
    ext t
    rw [show X i ω t = brownianWienerScale (a ^ 2)⁻¹ (R (B (k i) ω)) t from rfl,
      brownianWienerScale_inv_sq_apply a ha]
    simp only [reversedRows, unitTemperatureRows, ContinuousMap.coe_mk, R, k, a]
    congr 2
    congr 1
    omega
  rw [heq]
  refine ⟨Measurable.of_eval hX, ?_⟩
  -- Injective row selection and measurable transformations preserve independence.
  have hi : iIndepFun X P := (hind.precomp hk).comp (fun _ => S) (fun _ => hS)
  rw [hi.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)]
  simp only [hlaw, brownianInputLaw]

end KPZErgodicity

end
