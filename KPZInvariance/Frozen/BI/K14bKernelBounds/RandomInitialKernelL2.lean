module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable abbrev RandomInitialKernelL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) :=
  Lp ℝ 2 ((P.prod (volume : Measure (Fin n → ℝ))).prod
    (volume : Measure (Fin n → ℝ)))

end KPZInvariance

end
