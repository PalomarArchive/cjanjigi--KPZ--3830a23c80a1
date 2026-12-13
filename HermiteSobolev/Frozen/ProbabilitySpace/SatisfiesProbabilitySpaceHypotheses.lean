module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.Symmetry.Symmetry
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import HermiteSobolev.Frozen.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Mixing.IsStronglyMixing
public import HermiteSobolev.Frozen.ProbabilitySpace.NoiseSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.SymmetryGroup
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

def SatisfiesProbabilitySpaceHypotheses {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (P : Measure Ω) (W : L2 → Ω → ℝ) (U : L2Actions)
    (G : Symmetry → Ω ≃ₜ Ω) : Prop :=
  PolishSpace Ω ∧ borel Ω ≤ ‹MeasurableSpace Ω› ∧ P.IsComplete ∧
  IsProbabilityMeasure P ∧ IsWhiteNoise P W ∧
  (∀ g ∈ symmetryGroup G, MeasurePreserving g P P) ∧
  (∀ (q : Symmetry) (f : L2),
    ∀ᵐ ω ∂P, W f (G q ω) = W (U.val (inverseSymmetry q) f) ω) ∧
  ∃ hFW : noiseSigma P W ≤ ‹MeasurableSpace Ω›,
    (∀ g ∈ symmetryGroup G,
      @MeasurePreserving Ω Ω (noiseSigma P W) (noiseSigma P W)
        g (P.trim hFW) (P.trim hFW)) ∧
    (∀ s y : ℝ, (s, y) ≠ (0, 0) →
      @IsStronglyMixing Ω (noiseSigma P W) (P.trim hFW) (G (.shift s y))) ∧
    (∀ s a : ℝ, a ≠ 0 →
      @IsStronglyMixing Ω (noiseSigma P W) (P.trim hFW) (G (.shear s a)))

end HermiteSobolev

end

end
