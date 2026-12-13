module

public import GreensCDRP.Frozen.KMG.KmgForwardKernel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgForwardDeterminant (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (ζ : ↥icm)
    (hdom : HasFinitePositiveForwardBoundaryValues z β s r t hsr hrt ζ) {n : ℕ}
    (y w : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => kmgForwardKernel z β s r t hsr hrt ζ hdom (y i) (w j))

end GreensCDRP

end
