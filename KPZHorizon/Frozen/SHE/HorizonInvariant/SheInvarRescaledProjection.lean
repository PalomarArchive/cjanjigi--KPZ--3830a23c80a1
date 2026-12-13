module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles
public import Mathlib.Tactic.FunProp
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarDrift
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarCenter

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def sheInvarRescaledProjection (β : PositiveTemperature) (N : ℕ+)
    {k : ℕ} (lam : Fin k → ℝ) (H : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  PathLaws.WholeLine.bundleProfiles (fun i =>
    ⟨fun x => Real.exp ((sheInvarTemperature β N).1 *
        H.1 (sheInvarDrift β N (lam i)) (x * Real.sqrt (N : ℝ)) -
          sheInvarCenter β N * x), by fun_prop⟩)

end KPZHorizon

end
