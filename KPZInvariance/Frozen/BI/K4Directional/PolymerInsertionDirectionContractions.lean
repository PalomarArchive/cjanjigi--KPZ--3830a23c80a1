-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem polymer_insertion_direction_contractions (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) volume 0 T ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁) X₂ =
      -(∫ v in (0 : ℝ)..(T : ℝ), deriv (φ.covariance ε)
        (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂ =
      φ.covariancePrimitive ε (X₁ ⟨T, T.2, le_rfl⟩) +
        φ.covariancePrimitive ε (X₂ ⟨T, T.2, le_rfl⟩ - X₁ ⟨T, T.2, le_rfl⟩) ∧
    |polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂| ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymer_insertion_direction_contractions_provider φ ε s T X₁ X₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
