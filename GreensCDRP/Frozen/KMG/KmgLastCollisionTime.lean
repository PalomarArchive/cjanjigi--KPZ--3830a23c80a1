module

public import GreensCDRP.Frozen.KMG.KmgCollisionTimes

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgLastCollisionTime {n : ℕ} {s t : ℝ}
    (X : Fin n → Path s t) : EReal := sSup (kmgCollisionTimes X)

end GreensCDRP

end
