module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MeasureTheory

namespace GreensCDRP

def she_initial_data (f : ℝ → ℝ) : Prop :=
  AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧
    ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * f x)

end GreensCDRP

end
