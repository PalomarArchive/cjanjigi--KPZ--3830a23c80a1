module

public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.CoSheS

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`: observations of the Green field and state evolution over [S,T]. -/
@[instance_reducible]
noncomputable def history {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S T : ℝ) : MeasurableSpace (Sample M × State) :=
  (⨆ q : {q : US S // q.1.2.2.1 ≤ T}, MeasurableSpace.comap
    (fun z : Sample M × State => coSheS M S z.1.1 q.1) inferInstance) ⊔
  ⨆ t : {t : Set.Ici S // (t : ℝ) ≤ T}, MeasurableSpace.comap
    (fun z : Sample M × State => sols M S t.1 z.1 z.2) inferInstance

end KPZErgodicity.AppendixCExtension

end
