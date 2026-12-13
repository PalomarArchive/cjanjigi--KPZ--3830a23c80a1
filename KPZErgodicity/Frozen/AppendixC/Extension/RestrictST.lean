module

public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`: restriction Γ_S → Γ_T for S ≤ T. -/
def restrictST {S T : ℝ} (h : S ≤ T) (p : GammaS S) : GammaS T :=
  (p.1.comp ⟨fun q => ⟨q.1, h.trans q.2.1, q.2.2⟩, by fun_prop⟩,
   p.2.comp ⟨fun q => ⟨q.1, h.trans q.2.1, h.trans q.2.2⟩, by fun_prop⟩)

end KPZErgodicity.AppendixCExtension

end
