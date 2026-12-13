module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotient
public import KPZErgodicity.Frozen.AppendixD.AllQuotientProjection
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

noncomputable def expHeightState (h : HeightState) : AppendixCExtension.State :=
  ⟨expHeightProfile h.1, by change Real.exp (h.1.1 0) = 1; rw [h.2, Real.exp_zero]⟩

end KPZErgodicity

end
