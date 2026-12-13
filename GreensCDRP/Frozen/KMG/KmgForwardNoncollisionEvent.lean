module

public import GreensCDRP.Frozen.KMG.KmgFirstCollisionTime

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def kmgForwardNoncollisionEvent {n : ℕ} {s t : ℝ} (r : ↥(Icc s t))
    (B : Fin n → Set ℝ) : Set (Fin n → Path s t) :=
  {X | (∀ i, X i r ∈ B i) ∧ (r.1 : EReal) < kmgFirstCollisionTime X}

end GreensCDRP

end
