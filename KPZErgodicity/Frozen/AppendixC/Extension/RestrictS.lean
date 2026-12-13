module

public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:bfP3`: restriction Γ → Γ_S. -/
def restrictS (S : ℝ) (p : Gamma) : GammaS S :=
  (p.1.comp ⟨fun q => ⟨q.1, q.2.2⟩, by fun_prop⟩,
   p.2.comp ⟨Subtype.val, continuous_subtype_val⟩)

end KPZErgodicity.AppendixCExtension

end
