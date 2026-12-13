module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.HermiteWeight
public import HermiteSobolev.Frozen.Space.H

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

def IsSchwartzEmbedding (J : Schwartz →L[ℝ] H) : Prop :=
  ∀ (f : Schwartz) (i : ℕ × ℕ),
    Integrable (fun z => f z * planeHermite i z) volume ∧
    J f i = hermiteWeight i * ∫ z, f z * planeHermite i z

end HermiteSobolev

end

end
