module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open MeasureTheory

namespace KPZHorizon

def boundary_mean_growth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x : ℝ,
    Integrable (fun ω => f ω x) P ∧
      (∫ ω, f ω x ∂P) ≤ Real.exp (α * |x|)

end KPZHorizon

end
