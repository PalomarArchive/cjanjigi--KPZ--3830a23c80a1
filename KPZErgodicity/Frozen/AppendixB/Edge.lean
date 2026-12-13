module

public import KPZErgodicity.Frozen.AppendixB.BasisVector

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The coordinate increment F(0,e_i) appearing in `sup b` and in m(F). -/
def edge {d : ℕ} {Ω : Type*} (F : Ω → Space d → Space d → ℝ) (i : Fin d) : Ω → ℝ :=
  fun ω => F ω 0 (basisVector i)

end KPZErgodicity.AppendixB

end
