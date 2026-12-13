module

public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolution

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `pr:IC:1`, `CICM`: the domain on which a solution profile is positive, finite and admissible. -/
def IsRegularAt {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S) (ω : Ω) (f : Profile) : Prop :=
  (∀ x, 0 < physicalSolution M S t ω f x ∧ physicalSolution M S t ω f x < ∞) ∧
  (fun x => (physicalSolution M S t ω f x).toReal) ∈ GreensCDRP.cicm

end KPZErgodicity.AppendixCExtension

end
