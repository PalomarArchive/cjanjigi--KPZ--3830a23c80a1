module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex

@[expose] public section

open MeasureTheory

namespace PathLaws.Simplex

noncomputable def simplexMeasure (k : ℕ) (x y : ℝ) : Measure (orderedSimplex k x y) :=
  volume.comap (Subtype.val : orderedSimplex k x y → (Fin k → ℝ))

end PathLaws.Simplex

end
