module

public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- Local boundedness of `log g`, the regularity premise of `specialW`. -/
def locally_bounded_log (g : ℝ → PositiveReal) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, |Real.log (g x : ℝ)| ≤ M

end

end KPZErgodicity.AppendixC

end
