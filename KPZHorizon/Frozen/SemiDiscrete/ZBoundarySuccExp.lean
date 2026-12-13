-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.SdLayerWeight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
import KPZHorizon.SemiDiscrete

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete
universe u

namespace KPZHorizon

theorem zBoundary_succ_exp (β : PositiveTemperature) (B : Environment) (n : ℕ)
    (Y : C(ℝ, ℝ)) (h : boundary_path_domain B β (n : ℤ) (expProfile β Y))
    (hnext : boundary_path_domain B β ((n : ℤ) + 1) (expProfile β Y)) (y : ℝ) :
    Integrable (sdLayerWeight β B n (expProfile β Y) h y)
        (volume.comap (Subtype.val : Set.Iic y → ℝ)) ∧
      (zBoundary B β ((n : ℤ) + 1) (expProfile β Y) y (hnext y)).1 =
        ∫ w : Set.Iic y, sdLayerWeight β B n (expProfile β Y) h y w
          ∂(volume.comap (Subtype.val : Set.Iic y → ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.zBoundary_succ_exp_provider β B n Y h hnext y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
