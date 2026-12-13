module

public import PathLaws.Frozen.KH.Intertwining.IntertwiningIPrimeWeight
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegralInput

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

noncomputable def intertwiningIPrime (p : IntertwiningIntegralInput) (y : ℝ) : ℝ :=
  ∫ x in Set.Iic y, intertwiningIPrimeWeight p.1 x

end PathLaws.Queues

end
