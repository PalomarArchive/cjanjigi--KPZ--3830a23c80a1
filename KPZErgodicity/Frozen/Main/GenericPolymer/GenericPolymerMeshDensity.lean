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
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerDensity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

noncomputable def genericPolymerMeshDensity (γ : AppendixCExtension.Gamma)
    (t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (u : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, genericPolymerDensity γ
    (τ i.castSucc).1 (τ i.succ).1 (hτ (Fin.castSucc_lt_succ (i := i)))
    (Fin.snoc (α := fun _ => ℝ) u y i.castSucc) (Fin.snoc (α := fun _ => ℝ) u y i.succ)

end KPZErgodicity

end
