-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace GaussianAnalysis

theorem exists_jointly_measurable_representative {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    [CompleteSpace F]
    (P : Measure Ω) (T : E →L[ℝ] Lp F 2 P) :
    ∃ r : E × Ω → F,
      StronglyMeasurable r ∧
      ∀ e, (fun ω => r (e, ω)) =ᵐ[P] (T e : Ω → F) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_jointly_measurable_representative_provider P T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
