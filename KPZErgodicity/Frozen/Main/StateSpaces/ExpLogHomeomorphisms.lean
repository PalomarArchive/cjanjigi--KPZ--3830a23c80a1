-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.LogDensityProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.LogDensityState
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

theorem exp_log_homeomorphisms :
    Function.LeftInverse logDensityProfile expHeightProfile ∧
      Function.RightInverse logDensityProfile expHeightProfile ∧
      Continuous expHeightProfile ∧ Continuous logDensityProfile ∧
      Function.LeftInverse logDensityState expHeightState ∧
      Function.RightInverse logDensityState expHeightState ∧
      Continuous expHeightState ∧ Continuous logDensityState :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exp_log_homeomorphisms_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
