module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Measurability of field suprema

Box suprema, reciprocal suprema, and gap-box Hölder seminorms are measurable, as needed for
`prop:rncont` and `cor:growth`.
-/

open MeasureTheory
open scoped ENNReal

public section
namespace GreensCDRP
universe u

/-- The supremum of powered absolute field values on a box is measurable. Source: `prop:rncont`. -/
theorem measurable_rnField_box_sup
    {Ω : Type u} [MeasurableSpace Ω] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : Measurable Z) (T K B p : ℝ) :
    Measurable (fun ω => ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
      ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p) := by
  have hm : Measurable (fun z : C(↥timeOrderedQuadruples × ℝ, ℝ) =>
      ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B), ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p) := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro q
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_eval_const _).abs)).lowerSemicontinuous
  exact hm.comp (f := Z) hZ

/-- The guarded reciprocal-power supremum on a box is measurable. Source: `prop:rncont`. -/
theorem measurable_rnField_box_inv_sup
    {Ω : Type u} [MeasurableSpace Ω] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : Measurable Z) (T K B p : ℝ) (hp : 0 < p) :
    Measurable (fun ω => ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
      if Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2) ≤ 0 then (∞ : ℝ≥0∞)
      else ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ (-p)) := by
  have heq : ∀ r : ℝ, (if r ≤ 0 then (∞ : ℝ≥0∞)
      else ENNReal.ofReal |r| ^ (-p)) = ENNReal.ofReal r ^ (-p) := by
    intro r
    by_cases hr : r ≤ 0
    · rw [ite_eq_left hr, ENNReal.ofReal_eq_zero.2 hr,
        ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hp)]
    · rw [ite_eq_right hr, abs_of_pos (lt_of_not_ge hr)]
  simp_rw [heq]
  have hm : Measurable (fun z : C(↥timeOrderedQuadruples × ℝ, ℝ) =>
      ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B), ENNReal.ofReal (z (⟨q.1.1, q.2.1.1⟩, q.1.2)) ^ (-p)) := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro q
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_eval_const _))).lowerSemicontinuous
  exact hm.comp (f := Z) hZ

/-- The joint Hölder seminorm on a gap box is measurable. Source: `prop:rncont`. -/
theorem measurable_rnField_gap_holder
    {Ω : Type u} [MeasurableSpace Ω] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : Measurable Z) (T K B δ α γ η : ℝ) :
    Measurable (fun ω =>
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) := by
  have hm : Measurable (fun z : C(↥timeOrderedQuadruples × ℝ, ℝ) =>
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B)
        (fun q => z (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) := by
    apply LowerSemicontinuous.measurable
    delta endpointInverseTemperatureHolderSeminorm
    apply lowerSemicontinuous_iSup
    intro q
    apply lowerSemicontinuous_iSup
    intro r
    apply lowerSemicontinuous_iSup
    intro hqr
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_eval_const _).sub (continuous_eval_const _)).abs.div_const _)).lowerSemicontinuous
  exact hm.comp (f := Z) hZ

end GreensCDRP
end
