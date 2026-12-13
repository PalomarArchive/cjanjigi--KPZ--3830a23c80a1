module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace GreensCDRP

noncomputable def heat (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) *
    Set.indicator (Set.Ioi 0) (fun _ => 1) t

end GreensCDRP

end
