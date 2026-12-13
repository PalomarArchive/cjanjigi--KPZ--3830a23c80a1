module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Normalized and unnormalized Green's functions

The normalized function is defined on the closed time-ordered domain. The Green's function
at strictly ordered times is the normalized value multiplied by the heat kernel.
-/

@[expose] public section

namespace GreensCDRP

/-- A sample of the continuous normalized Green's function of arXiv:2208.11255v3,
lines 211–220, with endpoint coordinates `(s, y, t, x)` and inverse temperature `β`.
The continuous-map space carries the compact-open topology and its Borel σ-algebra. -/
abbrev NormalizedGreenFunction := C(↥timeOrderedQuadruples × ℝ, ℝ)

/-- A sample-indexed field of continuous normalized Green's functions. -/
abbrev NormalizedGreenField (Ω : Type*) := Ω → NormalizedGreenFunction

/-- The normalized Green's function `𝒵̃_β(t, x | s, y)` at `s ≤ t`. -/
def normalizedGreen (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s ≤ t) : ℝ :=
  z (⟨(s, y, t, x), h⟩, β)

/-- The Green's function `Z_β(t, x | s, y)` at `s < t` from the continuous normalized
function, as in arXiv:2208.11255v3, lines 237–239. -/
noncomputable def greenFunction (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) : ℝ :=
  heat (t - s) (x - y) * normalizedGreen z β s y t x h.le

end GreensCDRP

end
