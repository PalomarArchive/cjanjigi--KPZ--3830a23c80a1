module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnFieldMomentFamily

/-! # The unit lower bound for the printed moment envelope

The time-zero value supplies the lower bound used in amended E13 for
`prop:rncont`(iii).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- The moment envelope in `prop:rncont`(iii) is at least one because its horizon
contains time zero, where the field equals one (`lem:mombd`, amended E13). -/
theorem isRnField_moment_envelope_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    (a T B : ℝ) (hT : 0 ≤ T) :
    1 ≤ ⨆ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      ∫⁻ ω, (if a = 0 then 1 else if a < 0 ∧ Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ≤ 0 then ∞
        else ENNReal.ofReal |Z ω (⟨(0, 0, t, 0), ht.1⟩, B)| ^ a) ∂P := by
  exact hZ.one_le_moment_envelope a T B hT

end GreensCDRP

end
