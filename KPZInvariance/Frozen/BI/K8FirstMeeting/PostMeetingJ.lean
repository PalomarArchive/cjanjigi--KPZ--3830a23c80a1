module

public import KPZInvariance.Frozen.BI.K7APathFunctional.PathFunctionalJ
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathDifference
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingStop

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def postMeetingJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  pathFunctionalJ φ ε (pathDifference p.1 p.2) (firstMeetingStop p)
    ⟨⟨T, le_rfl⟩, (firstMeetingStop p).2⟩

end KPZInvariance

end
