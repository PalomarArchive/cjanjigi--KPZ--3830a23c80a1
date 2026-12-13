module

public import GreensCDRP.Frozen.KMG.KmgLastCollisionTime

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

def kmgBackwardNoncollisionEvent {n : ℕ} {s t : ℝ} (r : ↥(Icc s t))
    (B : Fin n → Set ℝ) : Set (Fin n → Path s t) :=
  {X | (∀ i, X i r ∈ B i) ∧ kmgLastCollisionTime X < (r.1 : EReal)}

end GreensCDRP

end
