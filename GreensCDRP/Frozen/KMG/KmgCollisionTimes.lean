module

public import GreensCDRP.Polymer.PathLaw
public import Mathlib.Data.EReal.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def kmgCollisionTimes {n : ℕ} {s t : ℝ} (X : Fin n → Path s t) : Set EReal :=
  {v | ∃ r : ↥(Icc s t), v = (r.1 : EReal) ∧
    ∃ i j : Fin n, i ≠ j ∧ X i r = X j r}

end GreensCDRP

end
