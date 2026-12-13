-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem polymer_gaussian_process_isonormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P) :
    GaussianAnalysis.IsIsonormalProcess P (polymerGaussianProcess S ζ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymer_gaussian_process_isonormal_provider P S ζ hζ hindep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
