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

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

@[instance_reducible]
noncomputable def originalNoiseSigma (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) :
    MeasurableSpace HermiteSobolev.HDual :=
  @GreensCDRP.noiseSigma _ (HermiteSobolev.completedSigma P)
    (HermiteSobolev.completedMeasure P) W ⊥ ⊤ bot_lt_top

end KPZErgodicity

end
