module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularAt

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `CICM`, `NEind`: real-valued solution profile, only on its positive finite CICM domain. -/
noncomputable def solutionProfile {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S)
    (ω : Ω) (f : Profile) (h : IsRegularAt M S t ω f) : Profile :=
  ⟨fun x => (physicalSolution M S t ω f x).toReal, h.2⟩

end KPZErgodicity.AppendixCExtension

end
