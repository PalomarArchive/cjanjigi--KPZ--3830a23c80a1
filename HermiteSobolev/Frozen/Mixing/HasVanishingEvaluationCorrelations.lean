module

public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open Filter
open scoped Topology

def HasVanishingEvaluationCorrelations (m : MeasurableSpace HDual) (P : @Measure HDual m)
    (G : HDual →L[ℝ] HDual) : Prop :=
  letI : MeasurableSpace HDual := m
  ∀ f g : H,
    (∀ n : ℕ, Integrable (fun φ => evaluation f φ * evaluation g ((G^[n]) φ)) P) ∧
    Tendsto (fun n : ℕ => ∫ φ, evaluation f φ * evaluation g ((G^[n]) φ) ∂P)
      atTop (𝓝 0)

end HermiteSobolev

end

end
