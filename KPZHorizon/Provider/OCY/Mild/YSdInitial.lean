module

public import KPZHorizon.OCY.Mild

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- The initial value in the remark following H, Lemma Yrep. -/
theorem ySd_initial_provider (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (x : ℝ) :
    ySd B γ mn ⟨(x, x), le_rfl⟩ = if mn.1.2 = mn.1.1 then 1 else 0 := by
  exact ySd_initial_impl B γ mn x

end KPZHorizon

end
