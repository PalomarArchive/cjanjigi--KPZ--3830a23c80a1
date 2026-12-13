-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem isBrownianVectorOn_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i,
      IsBrownianReal (fun u w => w u) (W i).toMeasure)
    (T : ℝ≥0) :
    IsBrownianVectorOn
      (brownianVectorNaturalFiltration (ι := ι))
      (1 : Matrix ι ι ℝ) T
      (fun u w => brownianVectorEval u.1 w)
      (Measure.pi (fun i => (W i).toMeasure)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isBrownianVectorOn_pi_provider W hW T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
