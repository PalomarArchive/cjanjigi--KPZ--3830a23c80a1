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
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Tactic.FunProp
public import ErgodicTheory.AEFactor
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.BusemannCovariance.BusemannLaw
public import KPZErgodicity.Frozen.Main.BusemannErgodicity.SignedShiftInvariant
public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

theorem busemann_totally_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (r z : ℝ) (hrz : (r,z) ≠ (0,0)) (A : Set SignedCocycle)
    (hA : @MeasurableSet _ signedCocycleSigma A)
    (hinv : signed_shift_invariant r z A) :
    busemannLaw P.1 B A = 0 ∨ busemannLaw P.1 B A = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.busemann_totally_ergodic_provider ι P W hW hrecall Z hZ B hB r z hrz A hA hinv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
