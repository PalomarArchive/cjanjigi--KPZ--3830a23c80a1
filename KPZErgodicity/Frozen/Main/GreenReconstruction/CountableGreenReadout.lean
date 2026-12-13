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
public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadoutType

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

noncomputable def countableGreenReadout (z : GreensCDRP.NormalizedGreenFunction) :
    CountableGreenReadout :=
  fun q => GreensCDRP.sheGreen z 1
    ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
      by
        change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ)
        exact Rat.cast_lt.mpr q.2⟩

end KPZErgodicity

end
