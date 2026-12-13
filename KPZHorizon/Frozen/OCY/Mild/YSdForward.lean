module

public import KPZHorizon.Frozen.OCY.Mild.YSd

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open scoped NNReal

namespace KPZHorizon

noncomputable def ySdForward {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (γ : InverseTemperature) (mn : LevelInterval)
    (j : Set.Icc mn.1.1 mn.1.2) (x : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ySd (fun r => B r ω) γ ⟨(mn.1.1, j.1), j.2.1⟩
    ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩

end KPZHorizon

end
