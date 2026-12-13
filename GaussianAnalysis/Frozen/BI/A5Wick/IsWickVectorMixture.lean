module

public import GaussianAnalysis.Frozen.BI.A5Wick.WickExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

def IsWickVectorMixture {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω) (W : H → Ω → ℝ)
    (ν : Measure A) (k : A → H) (M : Ω → H) : Prop :=
  ∀ᵐ ω ∂P, Integrable (fun a => wickExp W (k a) ω • k a) ν ∧
    M ω = ∫ a, wickExp W (k a) ω • k a ∂ν

end GaussianAnalysis

end
