module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

def IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) : Prop :=
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

end GreensCDRP

end
