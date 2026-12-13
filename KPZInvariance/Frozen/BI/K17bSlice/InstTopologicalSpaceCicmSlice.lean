module

public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import GreensCDRP.Frozen.Assumptions.CICMTopology

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

noncomputable instance instTopologicalSpaceCicmSlice : TopologicalSpace CicmSlice :=
  TopologicalSpace.induced (fun u : CicmSlice => u.1) GreensCDRP.cicmTopology

end KPZInvariance
