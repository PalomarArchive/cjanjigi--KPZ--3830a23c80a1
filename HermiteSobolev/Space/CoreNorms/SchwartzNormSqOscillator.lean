module

public import HermiteSobolev.Space.CoreNorms

/-! The second oscillator iterate norm bridge (`eq:norm2`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The approved final characterization (`eq:norm2`). -/
theorem schwartz_norm_sq_oscillator_provider (J : SchwartzEmbedding) (f : Schwartz) :
    Integrable (fun z => |oscillator (oscillator f) z| ^ 2) volume ∧
    ‖J.val f‖ ^ 2 = ∫ z, |oscillator (oscillator f) z| ^ 2 := by
  exact SchwartzEmbedding.norm_sq_eq_integral_sq_oscillator_iterate_two J f

end HermiteSobolev
