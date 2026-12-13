module

public import KPZInvariance.Frozen.BI.K8FirstMeeting.PreMeetingJ
public import KPZInvariance.Frozen.BI.K8FirstMeeting.PairPathWeight
public import KPZInvariance.Frozen.BI.K8FirstMeeting.ReferencePairLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def firstMeetingDomain {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : Fin 2 → ℝ) : Set Ω :=
  {ω | (∀ i, ω ∈ polymerDomain S b φ ε s T ν (x i)) ∧
    Integrable (fun p => pairPathWeight S b φ ε s T p ω * preMeetingJ φ ε p)
      (referencePairLaw ν T x)}

end KPZInvariance

end
