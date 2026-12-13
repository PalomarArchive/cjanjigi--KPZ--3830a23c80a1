module

public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable def cicmDistance (f g : ↥cicm) : ℝ :=
  (∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 (sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)))) +
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f.1 y) -
      (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * g.1 y)|

end GreensCDRP

end

