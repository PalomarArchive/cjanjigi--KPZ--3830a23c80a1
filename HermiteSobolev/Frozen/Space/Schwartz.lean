module

public import HermiteSobolev.Frozen.Space.Plane
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

abbrev Schwartz := SchwartzMap Plane ℝ

end HermiteSobolev

end

end
