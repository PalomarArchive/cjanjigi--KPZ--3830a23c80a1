-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.KilledOccupationAux

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem intervalPotentialOccupation_real_formula {Ω : Type*}
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (K : ℝ≥0) (hbound : ∀ y, V y ≤ K)
    (X : ℝ≥0 → Ω → ℝ) (hX : HasContinuousPaths X)
    (σ τ : Ω → ℝ≥0) (ω : Ω) :
    IntegrableOn (fun v : ℝ => (V (X v.toNNReal ω) : ℝ))
        (Ioc (σ ω : ℝ) (τ ω : ℝ)) volume ∧
      intervalPotentialOccupation V X σ τ ω ≠ ⊤ ∧
      intervalPotentialOccupation V X σ τ ω =
        ENNReal.ofReal (∫ v : ℝ in Ioc (σ ω : ℝ) (τ ω : ℝ),
          (V (X v.toNNReal ω) : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.intervalPotentialOccupation_real_formula_provider V hV K hbound X hX σ τ ω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
