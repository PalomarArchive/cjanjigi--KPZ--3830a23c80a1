-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.ReversedRows
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
public import PathLaws.Polymer.OCY.EnsemblePartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

theorem ocy_first_curve_eq_log_zSd (N : ℕ) (T : OCYTransform N)
    (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (hB : ∀ i : Fin (N + 1), B (i.1 : ℤ) 0 = 0) (t : PositiveTime) :
    0 < (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
      ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 ∧
    T.1 (reversedRows N B) 0 t = Real.log
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.1), t.2.le⟩).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.ocy_first_curve_eq_log_zSd_provider N T B hB t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
