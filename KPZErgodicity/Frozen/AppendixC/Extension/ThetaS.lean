module

public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `th8`, `app:extend`: a nonnegative shift on a future path, still indexed from S. -/
def thetaS (S : ℝ) (u : ℝ) (hu : 0 ≤ u) (p : GammaS S) : GammaS S :=
  (p.1.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      q.2.1.trans (le_add_of_nonneg_right hu), by dsimp; linarith [q.2.2]⟩, by fun_prop⟩,
   p.2.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      q.2.1.trans (le_add_of_nonneg_right hu),
      q.2.2.trans (le_add_of_nonneg_right hu)⟩, by fun_prop⟩)

end KPZErgodicity.AppendixCExtension

end
