-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GreensCDRP.Computations.Provider.BridgeIncrementV2

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem integral_bridge_time_increment_sq_le_min_gap_le_one :
    ∀ T K : ℝ, 1 < T → 1 < K →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-K) K, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        10 * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
        (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
            (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
              heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
          10 / δ ^ 3 * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.integral_bridge_time_increment_sq_le_min_gap_le_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
