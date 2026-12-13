module

public import KPZInvariance.Frozen.BI.K17bSlice.InstTopologicalSpaceCicmSlice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

noncomputable instance instMeasurableSpaceCicmSlice : MeasurableSpace CicmSlice :=
  borel CicmSlice

end KPZInvariance
