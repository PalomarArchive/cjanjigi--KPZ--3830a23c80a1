module

public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegrals

@[expose] public section

namespace PathLaws.Queues

abbrev IntertwiningIntegralInput := {p : LowerTriangleInput // intertwining_integrals p}

end PathLaws.Queues

end
