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
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerMeshDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_backward_polymer (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (Q : BackwardPolymerLaw t) : Prop :=
  (∀ᵐ X ∂Q.toMeasure, X ⟨t, le_rfl⟩ = y) ∧
  ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ),
    (τ (Fin.last n)).1 = t →
    Q.toMeasure.map (fun X => fun i : Fin n => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal
        (backwardPolymerMeshDensity z b lam sig t y n τ hτ u))

end KPZErgodicity

end
