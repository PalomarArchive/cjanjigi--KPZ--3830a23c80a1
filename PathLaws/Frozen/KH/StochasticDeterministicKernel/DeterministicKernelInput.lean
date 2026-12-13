module

public import Mathlib.Basic.NNReal.Defs

@[expose] public section

open scoped NNReal

namespace PathLaws.StochasticIntegral

noncomputable def deterministicKernelInput
    {Ω : Type*} {T : ℝ≥0} (K : ℝ → ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ)
    (a t : Set.Iic T) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if a.1 < s ∧ s ≤ t.1 then K (t.1 : ℝ) (s : ℝ) * H s ω else 0

end PathLaws.StochasticIntegral

end
