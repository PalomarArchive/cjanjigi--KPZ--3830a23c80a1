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
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedLaw
public import KPZErgodicity.Frozen.Main.SpeedMixture.BusemannMixtureWeight

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def genericSpeedMixture (t : ℝ) (Q : BackwardPolymerLaw t)
    (b : SignedCocycle) (sig : BusemannSign) (x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ lam, busemannMixtureWeight b sig t x y lam ∂genericSpeedLaw t Q

end KPZErgodicity

end
