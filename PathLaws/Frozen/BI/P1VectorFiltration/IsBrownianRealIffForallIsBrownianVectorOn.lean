-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.VectorFiltration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

theorem isBrownianReal_iff_forall_isBrownianVectorOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ u, Measurable (X u)) :
    IsBrownianReal X P ↔
      ∀ T : ℝ≥0,
        IsBrownianVectorOn
          (Filtration.natural X (fun u => (hm u).stronglyMeasurable))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) T
          (fun u ω =>
            WithLp.toLp 2 (fun _ : Fin 1 => X u.1 ω)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isBrownianReal_iff_forall_isBrownianVectorOn_provider X P hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
