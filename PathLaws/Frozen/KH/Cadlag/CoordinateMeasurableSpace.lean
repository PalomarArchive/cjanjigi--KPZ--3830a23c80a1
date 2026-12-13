module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

instance coordinateMeasurableSpace (E : Type u) [TopologicalSpace E]
    [MeasurableSpace E] : MeasurableSpace (CadlagPath E) :=
  MeasurableSpace.comap (fun F : CadlagPath E => F.1) MeasurableSpace.pi

end PathLaws.Cadlag

end
