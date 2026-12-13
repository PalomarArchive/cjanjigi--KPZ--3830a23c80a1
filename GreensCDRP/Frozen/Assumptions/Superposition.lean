module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Defs

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

noncomputable def superposition (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s t x : ℝ) (h : s < t)
    (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) ∂μ

end GreensCDRP

end
