-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedScaledOcyBoundary
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedSheBoundary
import KPZHorizon.Provider.SHE.HorizonInvariant.ExistsSheInvarBoundaryCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

theorem exists_she_invar_boundary_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
      (∀ (N : ℕ+) (r : ℤ), PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N : ℕ+, iIndepFun (B N) P) ∧
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      ∀ (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k),
      ∃ N₀ : ℕ+, ∃ S : Set (Ω × HorizonPath),
        MeasurableSet S ∧ (P.prod μ) S = 1 ∧
      ∃ PS : ProbabilityMeasure S,
        Measure.map Subtype.val (PS : Measure S) = P.prod μ ∧
      ∃ U : ℕ+ → S → C(ℝ, Fin k → ℝ), ∃ V : S → C(ℝ, Fin k → ℝ),
        (∀ N : ℕ+, Measurable (U N)) ∧ Measurable V ∧
        (∀ (ω : S) (N : ℕ+), N₀ ≤ N →
          is_normalized_scaled_ocy_boundary (fun r => B N r ω.1.1)
            (sheInvarTemperature β N) N t ht
            (horizonExpProjection β lam.1 ω.1.2) (U N ω)) ∧
        (∀ ω : S, is_normalized_she_boundary (Z ω.1.1) β t ht
          (horizonExpProjection β lam.1 ω.1.2) (V ω)) ∧
        (∀ N : ℕ+, N₀ ≤ N →
          IdentDistrib (U N) (horizonExpProjection β lam.1) PS μ) ∧
        (∀ (m : ℕ) (y : Fin m → ℝ),
          TendstoInDistribution
            (fun (N : ℕ+) (ω : S) (j : Fin (m + 1)) =>
              U N ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) atTop
            (fun (ω : S) (j : Fin (m + 1)) =>
              V ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) (fun _ => PS) PS) ∧
        IdentDistrib V (horizonExpProjection β lam.1) PS μ ∧
        TendstoInDistribution U atTop V (fun _ => PS) PS :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_she_invar_boundary_coupling_provider P W hW β μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
