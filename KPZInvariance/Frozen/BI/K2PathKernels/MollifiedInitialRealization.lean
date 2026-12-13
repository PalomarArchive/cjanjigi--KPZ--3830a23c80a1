-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.PathKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem mollified_initial_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    (fun ω => mollifiedHeight φ ε (S.B ω) y) =ᵐ[P]
      (ζ (φ.intervalTest ε y) : Ω → ℝ) ∧
    (fun ω => mollifiedSlope φ ε (S.B ω) y) =ᵐ[P]
      (ζ (φ.slopeTest ε y) : Ω → ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollified_initial_realization_provider P S ζ hζ φ ε y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
