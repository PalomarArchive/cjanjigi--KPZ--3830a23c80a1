module

public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import Mathlib.Topology.ContinuousMap.Ordered

@[expose] public section

open MeasureTheory

namespace KPZInvariance

def cicmSliceInclusion (u : CicmSlice) : C(ℝ, ℝ) :=
  ⟨u.1.1, u.1.2.1⟩

end KPZInvariance
