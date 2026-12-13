module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

def productL2Translation {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (n : ℕ) (v : Fin n → ℝ) :
    Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) →ₗᵢ[ℝ]
      Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) :=
  Lp.compMeasurePreservingₗᵢ ℝ
    (Prod.map id (fun z : Fin n → ℝ => z - v))
    ((MeasurePreserving.id μ).prod (measurePreserving_sub_right volume v))

end GaussianAnalysis

end
