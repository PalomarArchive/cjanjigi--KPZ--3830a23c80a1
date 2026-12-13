module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.CompactOpen

@[expose] public section

namespace GreensCDRP

open scoped ENNReal NNReal

noncomputable def pathHolderSeminorm (η : ℝ) {s t : ℝ}
    (X : C(↥(Set.Icc s t), ℝ)) : ℝ≥0∞ :=
  ⨆ (u : ↥(Set.Icc s t)) (v : ↥(Set.Icc s t)) (_ : u ≠ v),
    ENNReal.ofReal (|X u - X v| / |u.1 - v.1| ^ η)

end GreensCDRP

end
