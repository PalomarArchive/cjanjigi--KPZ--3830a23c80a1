-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem initialSlope_shiftCoefficient (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂ =
      initialSlopeContraction φ ε
        (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialSlope_shiftCoefficient_provider φ ε s T X₁ X₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
