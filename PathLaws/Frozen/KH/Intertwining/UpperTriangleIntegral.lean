module

public import PathLaws.Frozen.KH.Intertwining.UpperTriangleWeight
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegralInput

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

noncomputable def upperTriangleIntegral (p : IntertwiningIntegralInput) (y : ℝ) : ℝ :=
  ∫ x in Set.Iic y, upperTriangleWeight p.1.1.1 p.1.1.2 x

end PathLaws.Queues

end
