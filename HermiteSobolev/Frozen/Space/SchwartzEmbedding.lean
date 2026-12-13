module

public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.IsSchwartzEmbedding

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

abbrev SchwartzEmbedding := {J : Schwartz →L[ℝ] H // IsSchwartzEmbedding J}

end HermiteSobolev

end

end
