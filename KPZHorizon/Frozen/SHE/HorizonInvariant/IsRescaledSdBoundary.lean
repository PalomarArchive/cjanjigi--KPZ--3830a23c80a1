module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.IsNormalizedSdBoundary
public import PathLaws.Frozen.KH.WholeLineProducts.ProfileCoordinate
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarDrift
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarCenter

@[expose] public section

open PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

def is_rescaled_sd_boundary (B : Environment) (β : PositiveTemperature) (N : ℕ+)
    (t : ℝ) {k : ℕ} (lam : Fin k → ℝ) (H : HorizonPath)
    (U : C(ℝ, Fin k → ℝ)) : Prop :=
  ∃ Q : C(ℝ, Fin k → ℝ),
    (∀ i : Fin k, is_normalized_sd_boundary (sheInvarTemperature β N) B
      ⌊t * (N : ℝ)⌋
      (expProfile (sheInvarTemperature β N) (H.1 (sheInvarDrift β N (lam i))))
      (PathLaws.WholeLine.profileCoordinate i Q)) ∧
    (∀ i : Fin k, 0 < Q (t * (N : ℝ)) i) ∧
    ∀ (y : ℝ) (i : Fin k),
      U y i = Real.exp (-(sheInvarCenter β N * y)) *
        Q (ocyBrownianCoordinate N t y) i / Q (t * (N : ℝ)) i

end KPZHorizon

end
