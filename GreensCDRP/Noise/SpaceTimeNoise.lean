module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise

/-!
# Space-time noise indexed by `L²(ℝ²)`
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- The underlying map of the space-time noise in arXiv:2208.11255v3, line 175.
The index `(t, x)` is time first, with Lebesgue measure. This type specifies the carrier only.
The white-noise law is `IsWhiteNoise P W`. -/
abbrev SpaceTimeNoise (Ω : Type*) := Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ

end GreensCDRP

end
