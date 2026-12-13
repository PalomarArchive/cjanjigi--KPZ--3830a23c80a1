module

public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

@[instance_reducible]
noncomputable def cicmTopology : TopologicalSpace ↥cicm :=
  TopologicalSpace.induced
    (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
  TopologicalSpace.induced
    (fun f : ↥cicm =>
      (⟨fun x : ℝ => (f.1 x)⁻¹,
        f.2.1.inv₀ (fun x : ℝ => ne_of_gt (f.2.2.1 x))⟩ : C(ℝ, ℝ))) inferInstance ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x)
      inferInstance

end GreensCDRP

end
