module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairOnNNReal
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.FirstMeetingTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def firstMeetingStop {T : ℝ≥0}
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) : Iic T :=
  ⟨PathLaws.firstMeetingTime T (pairOnNNReal p), by
    change PathLaws.firstMeetingTime T (pairOnNNReal p) ≤ T
    exact hittingBtwn_le (pairOnNNReal p)⟩

end KPZInvariance

end
