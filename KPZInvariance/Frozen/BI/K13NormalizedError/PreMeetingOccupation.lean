module

public import PathLaws.Frozen.BI.P9KilledOccupation.IntervalPotentialOccupation
public import KPZInvariance.Frozen.BI.K8FirstMeeting.SupportEntryStop
public import KPZInvariance.Frozen.BI.K8FirstMeeting.FirstMeetingStop
public import GaussianAnalysis.Frozen.BI.A1Mollifier.CovarianceProperties

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def preMeetingOccupation (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (n : ℕ)
    (p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ≥0∞ :=
  PathLaws.intervalPotentialOccupation
    (fun z => (⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0) ^ n)
    (fun u q => pathDifference q.1 q.2 ⟨min u T, min_le_right u T⟩)
    (fun q => (supportEntryStop φ ε q).1) (fun q => (firstMeetingStop q).1) p

end KPZInvariance

end
