module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

def InitialHeatIntegrable (s : ℝ) (X₀ : C(ℝ, ℝ)) : Prop :=
  ∀ (t : ℝ), s < t → ∀ x : ℝ, Integrable (fun z => heat (t - s) (x - z) * X₀ z)

end GreensCDRP

end
