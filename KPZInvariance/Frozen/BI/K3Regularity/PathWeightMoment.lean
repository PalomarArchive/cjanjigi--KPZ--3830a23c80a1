-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity.MollifiedMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem pathWeight_moment {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (p : ℝ)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => pathWeight S b φ ε s T X ω ^ p) P ∧
    (∫ ω, pathWeight S b φ ε s T X ω ^ p ∂P) ≤
      Real.exp ((p ^ 2 - p) * (T : ℝ) * φ.covariance ε 0 / 2 +
        p ^ 2 * |X ⟨T, T.2, le_rfl⟩| / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathWeight_moment_provider P S b φ ε hε s T hT p X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
