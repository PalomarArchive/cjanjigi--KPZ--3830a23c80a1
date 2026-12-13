-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem polymerLaw_probability {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) :
    Integrable (fun X => pathWeight S b φ ε s T X ω.1) (referencePathLaw ν T x) ∧
    (∫ X, pathWeight S b φ ε s T X ω.1 ∂referencePathLaw ν T x) =
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal ∧
    IsProbabilityMeasure (polymerLaw S b φ ε s T ν x ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymerLaw_probability_provider P S b φ ε s T ν x ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
