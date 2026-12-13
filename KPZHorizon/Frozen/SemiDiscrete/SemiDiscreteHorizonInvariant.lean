-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.Frozen.SemiDiscrete.IsNormalizedSdBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.WholeLineProducts.ProfileCoordinate
import KPZHorizon.SemiDiscreteInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

theorem semi_discrete_horizon_invariant {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (B : Ω → Environment)
    (hBmeas : ∀ j : ℕ, Measurable (fun ω => B ω (j : ℤ)))
    (hB : ∀ j : ℕ, IsTwoSidedBrownianReal (fun ω => B ω (j : ℤ)) P)
    (hBind : iIndepFun (fun (j : ℕ) ω => B ω (j : ℤ)) P)
    (hBH : IndepFun (fun ω (j : ℕ) => B ω (j : ℤ)) H P)
    (n k : ℕ) (lam : OrderedDrifts k) (hlam : ∀ i : Fin k, 0 < lam.1 i) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ Z : S → C(ℝ, Fin k → ℝ), Measurable Z ∧
          (∀ (ω : S) (i : Fin k), is_normalized_sd_boundary β (B ω.1) (n : ℤ)
            (expProfile β ((H ω.1).1 (lam.1 i)))
            (PathLaws.WholeLine.profileCoordinate i (Z ω))) ∧
          IdentDistrib Z (horizonExpProjection β lam.1) PS μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.semi_discrete_horizon_invariant_provider P β μ hμ H hH hHlaw B hBmeas hB hBind hBH n k lam hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
