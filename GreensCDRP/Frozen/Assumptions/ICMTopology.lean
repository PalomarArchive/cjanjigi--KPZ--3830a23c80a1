module

public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

@[instance_reducible]
noncomputable def icmTopology : TopologicalSpace ↥(icm ∪ {0}) :=
  (⨅ φ : {φ : ℝ → ℝ // Continuous φ ∧ HasCompactSupport φ},
    TopologicalSpace.induced
      (fun ζ : ↥(icm ∪ {0}) => ∫ x : ℝ, φ.1 x ∂ζ.1) inferInstance) ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun ζ : ↥(icm ∪ {0}) => ∫ y : ℝ, Real.exp (-(a.1 * y ^ 2)) ∂ζ.1)
      inferInstance

end GreensCDRP

end
