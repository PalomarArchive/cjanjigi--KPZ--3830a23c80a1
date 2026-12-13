module

public import KPZErgodicity.Frozen.AppendixC.Extension.SolutionProfile

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `solve-SHE`, `sec:unique`: domain of continuous CICM-valued physical paths;
this predicate guards the literal formula and is proved almost surely below. -/
structure IsRegularPath {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (ω : Ω) (f : Profile) : Prop where
  valid : ∀ t, IsRegularAt M S t ω f
  continuous : Continuous (fun t => solutionProfile M S t ω f (valid t))

end KPZErgodicity.AppendixCExtension

end
