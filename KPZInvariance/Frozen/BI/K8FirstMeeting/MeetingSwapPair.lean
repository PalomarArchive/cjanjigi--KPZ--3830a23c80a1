module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairOnNNReal
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairOnReal
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.FirstMeetingSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def meetingSwapPair {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  pairOnReal (PathLaws.firstMeetingSwap T (pairOnNNReal p))

end KPZInvariance

end
