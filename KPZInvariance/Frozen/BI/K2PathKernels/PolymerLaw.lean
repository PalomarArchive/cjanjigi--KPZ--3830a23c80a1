module

public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerDomain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def polymerLaw {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  (referencePathLaw ν T x).withDensity (fun X =>
    ENNReal.ofReal (pathWeight S b φ ε s T X ω.1) /
      mollifiedPartition S b φ ε s T ν x ω.1)

end KPZInvariance
