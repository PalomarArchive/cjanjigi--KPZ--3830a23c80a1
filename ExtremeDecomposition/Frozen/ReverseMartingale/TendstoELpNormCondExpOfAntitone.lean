-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import ExtremeDecomposition.Provider.ReverseMartingale.TendstoELpNormCondExpOfAntitone

@[expose] public section

open Filter MeasureTheory
open scoped MeasureTheory Topology

namespace ExtremeDecomposition

theorem tendsto_eLpNorm_condExp_of_antitone {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Ω → ℝ) (hf : Integrable f P) :
    Tendsto (fun n => eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 1 P) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by
  exact ExtremeDecomposition.tendsto_eLpNorm_condExp_of_antitone_provider P ℱ hℱ hℱ_le f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
