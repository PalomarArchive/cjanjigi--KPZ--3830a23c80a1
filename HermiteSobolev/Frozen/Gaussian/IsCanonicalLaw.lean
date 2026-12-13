module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

def IsCanonicalLaw (ι : Inclusion) (μ : Measure HDual) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : H,
    Integrable (fun φ => Complex.exp (Complex.I * (evaluation f φ : ℂ))) μ ∧
    (∫ φ, Complex.exp (Complex.I * (evaluation f φ : ℂ)) ∂μ) =
      Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ)

end HermiteSobolev

end

end
