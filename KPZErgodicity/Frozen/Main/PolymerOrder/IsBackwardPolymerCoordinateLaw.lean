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
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
public import GreensCDRP.Frozen.Assumptions.StochLE
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.StrictEdges.IsBusemannBackwardKernel
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def is_backward_polymer_coordinate_law (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (r t : ℝ) (hrt : r < t) (y : ℝ) (Q : BackwardPolymerLaw t) : Prop :=
  is_busemann_backward_kernel z b lam sig r t hrt y
    (Q.map (fun X => X ⟨r, hrt.le⟩))

end KPZErgodicity

end
