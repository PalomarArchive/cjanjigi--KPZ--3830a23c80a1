module

public import HermiteSobolev.Frozen.Hermite.GroundHermite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace HermiteSobolev

def hermite (n : ℕ) (x : ℝ) : ℝ :=
  (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ *
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n]) groundHermite x

end HermiteSobolev

end

end
