module

public import GaussianAnalysis.Frozen.BI.A5Wick.WickExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

def IsWickMixture {H Ω : Type*} [NormedAddCommGroup H] {A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω) (W : H → Ω → ℝ)
    (ν : Measure A) (k : A → H) (z : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Integrable (fun a => wickExp W (k a) ω) ν ∧
    z ω = ∫ a, wickExp W (k a) ω ∂ν

end GaussianAnalysis

end
