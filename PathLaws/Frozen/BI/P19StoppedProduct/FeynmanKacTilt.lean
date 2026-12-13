module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKac
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def feynmanKacTilt {ι : Type*} [Fintype ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ))) (D : SmoothFeynmanKacData ι) (T : ℝ≥0)
    (x : {y : EuclideanSpace ℝ ι //
      0 < feynmanKac μ D T y ∧ feynmanKac μ D T y ≠ ∞}) :
    Measure (ι → C(ℝ≥0, ℝ)) :=
  μ.withDensity (fun w => ENNReal.ofReal
    (feynmanKacWeight D T x.1 w / (feynmanKac μ D T x.1).toReal))

end PathLaws

end
