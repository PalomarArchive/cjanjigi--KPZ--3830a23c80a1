module

public import GreensCDRP.Frozen.Assumptions.Superposition

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

noncomputable def terminalSuperposition (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t y : ℝ) (h : s < t) (ζ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (heat (t - s) (x - y) *
    z (⟨(s, y, t, x), h.le⟩, β)) ∂ζ

end GreensCDRP

end
