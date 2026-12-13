module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.WithDensity
public import GreensCDRP.Frozen.SHE.SheInitialData

@[expose] public section

open MeasureTheory

namespace GreensCDRP

def she_solution_value (z : GreensCDRP.NormalizedGreenFunction)
    (β s t y : ℝ) (hst : s < t) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  she_initial_data f ∧
    let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))
    0 < GreensCDRP.superposition z β s t y hst μ ∧
    GreensCDRP.superposition z β s t y hst μ < ⊤ ∧
    Integrable (fun x => GreensCDRP.greenFunction z β s x t y hst * f x) ∧
    0 < v ∧
    v = (GreensCDRP.superposition z β s t y hst μ).toReal ∧
    v = ∫ x : ℝ, GreensCDRP.greenFunction z β s x t y hst * f x

end GreensCDRP

end
