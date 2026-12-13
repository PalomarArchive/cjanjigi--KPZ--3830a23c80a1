module

public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of the path Hölder seminorm

This supplies the seminorm measurability used in `lem:Qbridge`.
-/

public section

namespace GreensCDRP

/-- The path Hölder seminorm in `lem:Qbridge` is measurable for every exponent. -/
theorem measurable_pathHolder (s t η : ℝ) :
    Measurable (pathHolderSeminorm (s := s) (t := t) η) := by
  -- A supremum of lower semicontinuous functions is lower semicontinuous.
  apply LowerSemicontinuous.measurable
  unfold pathHolderSeminorm
  apply lowerSemicontinuous_iSup
  intro u
  apply lowerSemicontinuous_iSup
  intro v
  apply lowerSemicontinuous_iSup
  intro huv
  -- At a fixed pair the denominator is constant and evaluation is continuous.
  exact (ENNReal.continuous_ofReal.comp
    (((continuous_eval_const u).sub (continuous_eval_const v)).abs.div_const
      (|u.1 - v.1| ^ η))).lowerSemicontinuous

end GreensCDRP
