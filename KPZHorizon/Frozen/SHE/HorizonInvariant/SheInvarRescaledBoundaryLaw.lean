-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarDrift
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarRescaledProjection
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsRescaledSdBoundary
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedScaledOcyBoundary
import KPZHorizon.Provider.SHE.HorizonInvariant.SheInvarRescaledBoundaryLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem she_invar_rescaled_boundary_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) (N : ℕ+)
    (hlevel : (1 : ℤ) ≤ ⌊t * (N : ℝ)⌋)
    (hdrift : ∀ i : Fin k, 0 < sheInvarDrift β N (lam.1 i))
    (μN : Measure HorizonPath) (hμN : is_kpz_horizon_law (sheInvarTemperature β N) μN)
    (HN : Ω → HorizonPath) (hHN : Measurable HN) (hHNlaw : Measure.map HN P = μN)
    (B : Ω → Environment)
    (hBmeas : ∀ r : ℤ, Measurable (fun ω => B ω r))
    (hB : ∀ r : ℤ, PathLaws.IsTwoSidedBrownianReal (fun ω => B ω r) P)
    (hBind : iIndepFun (fun (r : ℤ) ω => B ω r) P)
    (hBH : IndepFun B HN P) :
    IdentDistrib (fun ω => sheInvarRescaledProjection β N lam.1 (HN ω))
      (horizonExpProjection β lam.1) P μ ∧
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, is_rescaled_sd_boundary (B ω.1) β N t lam.1 (HN ω.1) (U ω)) ∧
          (∀ ω : S, is_normalized_scaled_ocy_boundary (B ω.1)
            (sheInvarTemperature β N) N t ht
            (sheInvarRescaledProjection β N lam.1 (HN ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_invar_rescaled_boundary_law_provider P β μ hμ t ht k lam N hlevel hdrift μN hμN HN hHN hHNlaw B hBmeas hB hBind hBH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
