module

public import HermiteSobolev.Space.CoreIdentification

/-! The Schwartz density bridge (`eq:norm1`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- Schwartz core identification (`eq:norm1`, `sec:WNsetting`). -/
theorem schwartz_embedding_dense_provider (J : SchwartzEmbedding) : DenseRange J.val :=
  SchwartzEmbedding.denseRange J

end HermiteSobolev
