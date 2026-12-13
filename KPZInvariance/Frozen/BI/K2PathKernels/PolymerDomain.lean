module

public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedPartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def polymerDomain {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ) : Set Ω :=
  {ω | 0 < mollifiedPartition S b φ ε s T ν x ω ∧
    mollifiedPartition S b φ ε s T ν x ω < ⊤}

end KPZInvariance
