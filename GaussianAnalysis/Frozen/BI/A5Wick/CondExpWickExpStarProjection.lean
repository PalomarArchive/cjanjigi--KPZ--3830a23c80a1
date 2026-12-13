-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Exponential.WickAux

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace GaussianAnalysis

theorem condExp_wickExp_starProjection {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ K) (h : H) :
    gaussianCoordinateSigma W (fun i => (b i : H)) ≤ ‹MeasurableSpace Ω› ∧
    Integrable (wickExp W h) P ∧
    Integrable (wickExp W (K.starProjection h)) P ∧
    P[wickExp W h | gaussianCoordinateSigma W (fun i => (b i : H))] =ᵐ[P]
      wickExp W (K.starProjection h) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.condExp_wickExp_starProjection_provider P W hW K n b h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
