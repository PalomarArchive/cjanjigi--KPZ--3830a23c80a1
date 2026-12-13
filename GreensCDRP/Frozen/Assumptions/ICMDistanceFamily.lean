module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable def icmDistanceFamily
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η : ↥(icm ∪ {0})) : ℝ :=
  (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
    min 1 |(∫ x : ℝ, φ.1 j x ∂ζ.1) - (∫ x : ℝ, φ.1 j x ∂η.1)|) +
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
      (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1)|

end GreensCDRP

end

