module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
public import ExtremeDecomposition.Frozen.Core.Held.ZeroOneLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

noncomputable def pointProbabilityToZeroOneLaws {Ω : Type*} [MeasurableSpace Ω]
    (ω : Ω) : (zeroOneLaws : Set (ProbabilityMeasure Ω)) :=
  ⟨pointProbability ω, le_rfl, fun _ _ => Measure.dirac_apply_eq_zero_or_one⟩

end ExtremeDecomposition

end
