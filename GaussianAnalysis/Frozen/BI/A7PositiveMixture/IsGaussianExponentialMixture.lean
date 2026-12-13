module

public import GaussianAnalysis.Frozen.BI.A5Wick.WickExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
universe u v

namespace GaussianAnalysis

def IsGaussianExponentialMixture {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace A]
    (ν : Measure A) (k : A → E) (z : E → ℝ) : Prop :=
  ∀ b : E,
    Integrable (fun a => wickExp (fun h x : E => inner ℝ h x) (k a) b) ν ∧
    z b = ∫ a, wickExp (fun h x : E => inner ℝ h x) (k a) b ∂ν

end GaussianAnalysis

end
