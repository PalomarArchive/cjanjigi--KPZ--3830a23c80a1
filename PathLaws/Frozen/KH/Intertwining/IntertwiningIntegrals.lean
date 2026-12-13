module

public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIPrimeWeight
public import PathLaws.Frozen.KH.Intertwining.UpperTriangleWeight

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

def intertwining_integrals (p : LowerTriangleInput) : Prop :=
  ∀ y : ℝ, IntegrableOn (intertwiningIPrimeWeight p) (Set.Iic y) ∧
    IntegrableOn (upperTriangleWeight p.1.1 p.1.2) (Set.Iic y)

end PathLaws.Queues

end
