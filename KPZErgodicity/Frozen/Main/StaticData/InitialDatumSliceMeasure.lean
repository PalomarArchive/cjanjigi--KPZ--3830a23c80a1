module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

noncomputable def initialDatumSliceMeasure
    (f : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f r x : ℝ))

end KPZErgodicity

end
