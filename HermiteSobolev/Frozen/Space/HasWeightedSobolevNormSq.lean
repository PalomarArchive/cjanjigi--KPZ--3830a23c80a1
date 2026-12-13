module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PartialDeriv
public import HermiteSobolev.Frozen.Space.SobolevMultiIndices

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

def HasWeightedSobolevNormSq (f : Schwartz) (E : ℝ) : Prop :=
  Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
  E = (∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) +
    ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2

end HermiteSobolev

end

end
