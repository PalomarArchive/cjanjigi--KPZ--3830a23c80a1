module

public import GreensCDRP.Frozen.Assumptions.WalshElementaryIntegrands
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable def walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  (Submodule.span ℝ (walshElementaryIntegrands P s G 2)).topologicalClosure

end GreensCDRP

end
