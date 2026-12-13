-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalSlopeEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEmptyEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalCountableDenseEvent
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem exceptional_slopes_properties
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    (∀ t x c : ℝ, ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        exceptionalSlopes (B ω) =
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shift t x) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => lam - c) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shear t c) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => -lam) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))) ∧
    (∀ lam : ℝ,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) (exceptionalSlopeEvent B lam) ∧
      HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent B lam) = 0) ∧
    (HermiteSobolev.completedMeasure P.1 (exceptionalEmptyEvent B) = 1 ∨
      HermiteSobolev.completedMeasure P.1 (exceptionalCountableDenseEvent B) = 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exceptional_slopes_properties_provider ι U R P W hW hrecall Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
