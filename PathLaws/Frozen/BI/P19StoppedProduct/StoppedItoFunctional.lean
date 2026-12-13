module

public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def stoppedItoFunctional {T : ℝ≥0}
    (r : {f : ℝ → ℝ // ContDiff ℝ 2 f}) (d : C(Iic T, ℝ))
    (σ : Iic T) (τ : {v : Iic T // σ ≤ v}) : ℝ :=
  r.1 (d τ.1) - r.1 (d σ) - ∫ v : Iic T in {v | σ < v ∧ v ≤ τ.1},
    deriv (deriv r.1) (d v) ∂occupationTimeMeasure T

end PathLaws

end
