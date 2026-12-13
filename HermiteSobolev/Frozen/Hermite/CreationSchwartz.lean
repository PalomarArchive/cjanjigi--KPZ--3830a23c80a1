module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

noncomputable section

namespace HermiteSobolev

open scoped SchwartzMap

def creationSchwartz (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) f - SchwartzMap.derivCLM ℝ ℝ f

end HermiteSobolev

end

end
