module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.CanonicalNoise.Model

/-!
Reserved provider for `GreensCDRP.exists_completed_cdrp_model` in
`GreensCDRP/Frozen/CanonicalNoise/ExistsCompletedCdrpModel.lean` (sec:setting, S7, lem:cov, prop:cov, sec:prob-space, sec:WNsetting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- The completed canonical model carries the CDRP white noise, its compatible
filtrations at every starting time, and a normalized Green field
(CDRP S7, lem:cov, prop:cov; sec:prob-space, sec:WNsetting). -/
theorem exists_completed_cdrp_model_provider :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      HermiteSobolev.IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        MeasurePreserving g μ.val μ.val) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       HermiteSobolev.noiseSigma P W = completedSigma μ.val ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
       IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P W ∧
       (∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s)) ∧
       ∃ Z : NormalizedGreenField HDual, IsNormalizedGreenField P W Z) :=
  exists_completed_cdrp_model_aux

end GreensCDRP

end
