-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Characterization.Stein

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GaussianAnalysis

theorem hasGaussianLaw_fin_family_of_stein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (Y : Fin n → Ω → ℝ) (g : Fin n → H)
    (hY : ∀ i, Integrable (Y i) P)
    (hStein : ∀ a : Fin n → ℝ,
      satisfies_stein_identity (fun ω => ∑ i, a i * Y i ω) 0
        ⟨‖∑ i, a i • g i‖ ^ 2, sq_nonneg _⟩ P) :
    HasGaussianLaw (fun ω i => Y i ω) P ∧
      (∀ i, (∫ ω, Y i ω ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => Y i ω * Y j ω) P ∧
        (∫ ω, Y i ω * Y j ω ∂P) =
          inner ℝ (g i) (g j) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.hasGaussianLaw_fin_family_of_stein_provider Y g hY hStein
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
