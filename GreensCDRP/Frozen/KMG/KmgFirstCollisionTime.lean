module

public import GreensCDRP.Frozen.KMG.KmgCollisionTimes

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable def kmgFirstCollisionTime {n : ℕ} {s t : ℝ}
    (X : Fin n → Path s t) : EReal := sInf (kmgCollisionTimes X)

end GreensCDRP

end
