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
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def signedCocycleShear (r c : ℝ) (b : SignedCocycle) : SignedCocycle :=
  fun lam sig =>
    ⟨fun q => b (lam+c) sig
        ((q.1.1,q.1.2-c*(q.1.1-r)),(q.2.1,q.2.2-c*(q.2.1-r))) -
        (c*(q.2.2-q.1.2) - c^2/2*(q.2.1-q.1.1)),
      ((b (lam+c) sig).continuous.comp (by fun_prop)).sub (by fun_prop)⟩

end KPZErgodicity

end
