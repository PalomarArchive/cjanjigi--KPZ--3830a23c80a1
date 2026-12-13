module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.SupportEntryStopLeFirstMeetingStop
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathFunctionalJ
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathDifference
public import KPZInvariance.Frozen.BI.K8FirstMeeting.SupportEntryStop
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingStop

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def preMeetingJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  pathFunctionalJ φ ε (pathDifference p.1 p.2) (supportEntryStop φ ε p)
    ⟨firstMeetingStop p, supportEntryStop_le_firstMeetingStop φ ε p⟩

end KPZInvariance

end
