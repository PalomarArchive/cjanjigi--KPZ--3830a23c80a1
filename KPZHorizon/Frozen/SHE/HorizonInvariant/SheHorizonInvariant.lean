-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedSheBoundary
import KPZHorizon.Provider.SHE.HorizonInvariant.SheHorizonInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

theorem she_horizon_invariant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hHZ : IndepFun H (fun ω => GreensCDRP.sheGreen (Z ω) β.1) P)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, is_normalized_she_boundary (Z ω.1) β t ht
            (horizonExpProjection β lam.1 (H ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_horizon_invariant_provider P β μ hμ H hH hHlaw W hW Z hZ hHZ t ht k lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
