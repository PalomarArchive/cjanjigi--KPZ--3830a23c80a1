module

public import Mathlib.Data.Fin.Basic

@[expose] public section


namespace GaussianAnalysis.Transform

def parameterPowerMap {T : Type*} (F : T → T) (k : ℕ)
    (q : Fin k → T) : Fin k → T :=
  fun i => F (q i)

end GaussianAnalysis.Transform

end
