module

public import HermiteSobolev.Space.CoreIdentification

/-! The Schwartz injectivity bridge (`eq:norm1`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- Schwartz core identification (`eq:norm1`, `sec:WNsetting`). -/
theorem schwartz_embedding_injective_provider (J : SchwartzEmbedding) :
    Function.Injective J.val :=
  SchwartzEmbedding.injective J

end HermiteSobolev
