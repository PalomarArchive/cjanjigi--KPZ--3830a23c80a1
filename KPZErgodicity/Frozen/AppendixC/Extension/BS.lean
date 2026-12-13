module

public import KPZErgodicity.Frozen.AppendixC.Extension.ContinuousProfileValue
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.Sample

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b379`: literal logarithmic ratio on the positive finite continuous-path domain. -/
noncomputable def bS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (ω : Sample M) (f : State) : C(RS S, ℝ) where
  toFun q := Real.log (physicalSolution M S ⟨q.1.2.2.1, q.2.2⟩ ω.1 f.1 q.1.2.2.2).toReal -
    Real.log (physicalSolution M S ⟨q.1.1, q.2.1⟩ ω.1 f.1 q.1.2.1).toReal
  continuous_toFun := by
    have hc := (ω.2 S f.1).continuous
    apply Continuous.sub
    · apply Continuous.log
      · exact continuous_profile_value.comp ((hc.comp
          (by fun_prop : Continuous (fun q : RS S => (⟨q.1.2.2.1, q.2.2⟩ : Set.Ici S)))).prodMk
          (by fun_prop : Continuous (fun q : RS S => q.1.2.2.2)))
      · intro q
        exact (((ω.2 S f.1).valid ⟨q.1.2.2.1, q.2.2⟩).2.2.1 q.1.2.2.2).ne'
    · apply Continuous.log
      · exact continuous_profile_value.comp ((hc.comp
          (by fun_prop : Continuous (fun q : RS S => (⟨q.1.1, q.2.1⟩ : Set.Ici S)))).prodMk
          (by fun_prop : Continuous (fun q : RS S => q.1.2.1)))
      · intro q
        exact (((ω.2 S f.1).valid ⟨q.1.1, q.2.1⟩).2.2.1 q.1.2.1).ne'

end KPZErgodicity.AppendixCExtension

end
