-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem brownianVectorNaturalFiltration_eq_iSup {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ℝ≥0) :
    brownianVectorNaturalFiltration (ι := ι) u =
      ⨆ (i : ι) (v : ℝ≥0) (_ : v ≤ u),
        MeasurableSpace.comap
          (fun w : ι → C(ℝ≥0, ℝ) => w i v)
          (inferInstance : MeasurableSpace ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.brownianVectorNaturalFiltration_eq_iSup_provider u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
