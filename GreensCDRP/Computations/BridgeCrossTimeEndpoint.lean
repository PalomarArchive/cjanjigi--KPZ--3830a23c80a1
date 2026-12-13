module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GreensCDRP.Computations.Provider.BridgeCrossTime
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# The unit-gap endpoint of the CDRP bridge cross-term estimate

The estimate in `lem:withgap` of arXiv:2208.11255v3 extends to δ = 1.
The common parameter-integral calculation includes this endpoint
(amended D9 and E9).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- The CDRP cross-term bounds of `lem:withgap`, including the unit lower gap.
The common positive-gap calculation supplies the endpoint directly. -/
theorem integral_bridge_mul_bridge_time_bounds_Ioc :
    ∀ δ t h T : ℝ, δ ≤ 1 → 0 < δ → δ ≤ t → t ≤ t + h → t + h ≤ T → 1 < T → ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x))
        (Set.Ioo 0 t) ∧
      Real.sqrt (Real.pi * t) / 2 - T / (δ * Real.sqrt Real.pi) * Real.sqrt h -
          h * (Real.sqrt Real.pi * T ^ (3 / 2 : ℝ) / (8 * δ ^ 3)) * x ^ 2 ≤
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          heat (t + h - r) (x - z) * heat r z / heat (t + h) x *
            (heat (t - r) (x - z) * heat r z / heat t x)) ≤
        Real.sqrt (Real.pi * t) / 2 := by
  intro δ t h T _hδ1 hδ hδt hth hT _hT1 x
  exact Provider.integral_bridge_mul_bridge_time_bounds_of_pos δ t h T hδ hδt hth hT x

end GreensCDRP

end
