module

public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `th8`: simultaneous translation of both time coordinates of the joint path. -/
def theta (u : ℝ) (p : Gamma) : Gamma :=
  (p.1.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      by
        have h : q.1.1 < q.1.2.2.1 := q.2
        change q.1.1 + u < q.1.2.2.1 + u
        linarith⟩, by fun_prop⟩,
   p.2.comp ⟨fun q => (q.1 + u, q.2.1, q.2.2.1 + u, q.2.2.2), by fun_prop⟩)

end KPZErgodicity.AppendixCExtension

end
