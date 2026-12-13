module

public import GreensCDRP.Frozen.KMG.KmgBackwardKernel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgBackwardDeterminant (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (μ : ↥icm)
    (hdom : HasFinitePositiveBackwardBoundaryValues z β s r t hsr hrt μ) {n : ℕ}
    (x w : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => kmgBackwardKernel z β s r t hsr hrt μ hdom (x i) (w j))

end GreensCDRP

end
