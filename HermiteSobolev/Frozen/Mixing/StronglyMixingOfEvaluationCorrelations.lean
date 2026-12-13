-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.Mixing.HasVanishingEvaluationCorrelations
public import HermiteSobolev.Frozen.Mixing.IsStronglyMixing
import HermiteSobolev.Mixing.CorrelationCriterion

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem strongly_mixing_of_evaluation_correlations (ι : Inclusion) (μ : CanonicalMeasure ι)
    (G : HDual →L[ℝ] HDual) (hG : Function.Bijective G) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    MeasurePreserving G P P →
      HasVanishingEvaluationCorrelations (completedSigma μ.val) P G →
      IsStronglyMixing P G :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.strongly_mixing_of_evaluation_correlations_provider ι μ G hG
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
