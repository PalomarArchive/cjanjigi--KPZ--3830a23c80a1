-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Polymer.PathLaw
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerFamily
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastLaw
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerTailEvent
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerTailPullback
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastFilter
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastDiameter
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPositiveEvent
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerConditionalLaw
public import KPZErgodicity.Main.Provider.PolymerTail.BackwardPolymerHyperbolicity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

theorem backward_polymer_hyperbolicity
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
      (∀ t y : ℝ, ∃! R : BackwardPolymerLaw t,
        is_backward_polymer (Z ω) (B ω) lam .minus t y R) ∧
      ∀ Q : BackwardPolymerFamily,
        (∀ t y : ℝ, is_backward_polymer (Z ω) (B ω) lam .minus t y (Q t y)) →
        (∀ C : ℝ≥0, Tendsto (backwardPolymerPastDiameter Q C)
          (backwardPolymerPastFilter (-(C : ℝ))) (𝓝 0)) ∧
        ((∀ (r s x t y : ℝ) (hrs : r ≤ s) (hrt : r ≤ t)
            (A : BackwardPolymerTailEvent r),
          (Q s x).toMeasure (backwardPolymerTailPullback r s hrs A) =
            (Q t y).toMeasure (backwardPolymerTailPullback r t hrt A)) ∧
          ∀ (t y : ℝ) (A : BackwardPolymerTailEvent t),
            (Q t y).toMeasure A.1 = 0 ∨ (Q t y).toMeasure A.1 = 1) ∧
        ∀ (t y : ℝ) (A : BackwardPolymerPositiveEvent t (Q t y)),
          Tendsto (fun r : Set.Iic t => AppendixC.variationNorm
            (backwardPolymerPastLaw r.1 t r.2 (Q t y))
            (backwardPolymerPastLaw r.1 t r.2 (backwardPolymerConditionalLaw t (Q t y) A)))
            (backwardPolymerPastFilter t) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
