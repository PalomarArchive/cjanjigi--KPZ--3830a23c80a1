-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.NoiseSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.SymmetryGroup
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses
import HermiteSobolev.Space.ProbabilitySpaceModel

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

theorem exists_probability_space_model :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        MeasurePreserving g μ.val μ.val) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       noiseSigma P W = completedSigma μ.val ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact HermiteSobolev.exists_probability_space_model_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HermiteSobolev

end

end
-- FROZEN_ANCHOR_SUFFIX_END
