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
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadoutType
public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalBusemannSlopes
public import KPZErgodicity.Frozen.Main.GreenReconstruction.OriginalNoiseSigma
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsDenseGreenRatioLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def is_original_noise_busemann (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) : Prop :=
  @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B ∧
  @Measurable _ _ (originalNoiseSigma P W) signedCocycleSigma B ∧
  (∃ F : CountableGreenReadout → SignedCocycle,
    @Measurable _ _ inferInstance signedCocycleSigma F ∧
    ∀ ω, B ω = F (countableGreenReadout (Z ω))) ∧
  ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
    (∀ lam : ℚ, is_dense_green_ratio_limit (Z ω) lam (B ω (lam : ℝ) .minus)) ∧
    ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes
        (fun mu => B ω mu.1 .minus) lam sig q (B ω lam sig q)

end KPZErgodicity

end
