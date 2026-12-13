-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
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

theorem zBoundary_zero_exp (β : PositiveTemperature) (B : Environment)
    (Y : C(ℝ, ℝ)) (h : boundary_path_domain B β 0 (expProfile β Y)) (y : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (β.1 * (Y x + B 0 y - B 0 x))) (Set.Iic y) ∧
      (zBoundary B β 0 (expProfile β Y) y (h y)).1 =
        ∫ x in Set.Iic y, Real.exp (β.1 * (Y x + B 0 y - B 0 x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.zBoundary_zero_exp_provider β B Y h y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
