module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section


namespace GaussianAnalysis.MultipleIntegral

def orderedDomain {T : Type*} (τ : T → ℝ) (k : ℕ) : Set (Fin k → T) :=
  {q | StrictMono (fun i => τ (q i))}

end GaussianAnalysis.MultipleIntegral

end
