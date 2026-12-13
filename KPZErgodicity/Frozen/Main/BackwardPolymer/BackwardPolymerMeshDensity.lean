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
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def backwardPolymerMeshDensity (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) (u : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, backwardPolymerDensity z b lam sig
    (τ i.castSucc).1 (τ i.succ).1 (hτ (Fin.castSucc_lt_succ (i := i)))
    (Fin.snoc (α := fun _ => ℝ) u y i.castSucc) (Fin.snoc (α := fun _ => ℝ) u y i.succ)

end KPZErgodicity

end
