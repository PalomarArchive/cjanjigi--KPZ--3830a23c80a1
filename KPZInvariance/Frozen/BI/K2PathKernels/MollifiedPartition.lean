module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathWeight
public import KPZInvariance.Frozen.BI.K2PathKernels.ReferencePathLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def mollifiedPartition {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (pathWeight S b φ ε s T X ω) ∂referencePathLaw ν T x

end KPZInvariance
