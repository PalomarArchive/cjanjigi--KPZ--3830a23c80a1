module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace KPZInvariance

def fourPathPair (j k : Fin 2) : Fin 4 :=
  ⟨2 * j.val + k.val, by omega⟩

end KPZInvariance

end
