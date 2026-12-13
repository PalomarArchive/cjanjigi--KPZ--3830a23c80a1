module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Holder
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerMeshDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

def is_generic_polymer (γ : AppendixCExtension.Gamma) (t y : ℝ)
    (Q : BackwardPolymerLaw t) : Prop :=
  (∀ᵐ X ∂Q.toMeasure, X ⟨t, le_rfl⟩ = y) ∧
  ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ),
    (τ (Fin.last n)).1 = t →
    Q.toMeasure.map (fun X => fun i : Fin n => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n τ hτ u))

end KPZErgodicity

end
