module

public import GreensCDRP.Setting.GreenFunction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def greenDeterminant (z : NormalizedGreenFunction) (β s t : ℝ)
    (h : s < t) {n : ℕ} (y x : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => greenFunction z β s (y i) t (x j) h)

end GreensCDRP

end
