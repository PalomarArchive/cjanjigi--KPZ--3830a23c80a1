module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.ExteriorPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

def exteriorRestriction (N : ℕ) (a b : ℝ) (η : EnsemblePaths N) : ExteriorPaths N a b :=
  (fun i => η i.succ,
    ⟨fun t => η 0 t.1, by fun_prop⟩,
    ⟨fun t => η 0 t.1, by fun_prop⟩)

end PathLaws.Polymer.OCY

end
