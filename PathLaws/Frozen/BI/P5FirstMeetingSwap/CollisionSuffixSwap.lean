module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped NNReal

namespace PathLaws

noncomputable def collisionSuffixSwap (T : ℝ≥0) (r : Set.Iic T)
    (w : Fin 2 → C(Set.Iic T, ℝ)) (hcollision : w 0 r = w 1 r) :
    Fin 2 → C(Set.Iic T, ℝ) := by
  classical
  exact fun i =>
    { toFun := fun u =>
        if u.1 ≤ r.1 then w i u else w (Equiv.swap (0 : Fin 2) 1 i) u
      continuous_toFun := by
        apply continuous_if_le continuous_subtype_val continuous_const
          (w i).continuous.continuousOn
          (w (Equiv.swap (0 : Fin 2) 1 i)).continuous.continuousOn
        intro u hu
        have hur : u = r := Subtype.ext hu
        subst u
        fin_cases i
        · simpa using hcollision
        · simpa using hcollision.symm }

end PathLaws

end
