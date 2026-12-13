module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

noncomputable def topBondPotential (N : ℕ) (a b : ℝ) (ha : 0 < a) (η : EnsemblePaths N)
    (p : SegmentPaths a b) (s : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, if i.1 = 0 then
    Real.exp (η i.succ ⟨s.1, ha.trans_le s.2.1⟩ - p s) else 0

end PathLaws.Polymer.OCY

end
