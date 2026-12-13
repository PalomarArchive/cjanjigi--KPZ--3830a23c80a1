module

public import PathLaws.Frozen.KH.Intertwining.LowerTriangleWeight
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

noncomputable def intertwiningU (p : LowerTriangleInput) (x : ℝ) : ℝ :=
  ∫ w in Set.Iic x, lowerTriangleWeight p.1.1 p.1.2 w

end PathLaws.Queues

end
