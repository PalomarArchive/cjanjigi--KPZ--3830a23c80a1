module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

namespace HermiteSobolev

def IsHilbertSchmidt {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : HilbertBasis I ℝ E) (A : E →L[ℝ] F) : Prop :=
  Summable (fun i => ‖A (b i)‖ ^ 2)

end HermiteSobolev

end

end
