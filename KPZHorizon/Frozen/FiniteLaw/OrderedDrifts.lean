module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace KPZHorizon

abbrev OrderedDrifts (n : ℕ) := {lam : Fin n → ℝ // StrictMono lam}

end KPZHorizon

end
