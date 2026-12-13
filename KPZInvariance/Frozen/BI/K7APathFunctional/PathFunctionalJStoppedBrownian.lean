-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_stopped_brownian (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (D : Ω → C(Iic T, ℝ)) (d : ℝ)
    (hD : PathLaws.IsBrownianVectorOn ℱ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => D ω u - d)) P)
    (a b : Ω → Iic T)
    (ha : IsStoppingTime ℱ (fun ω => ((a ω).1 : WithTop ℝ≥0)))
    (hb : IsStoppingTime ℱ (fun ω => ((b ω).1 : WithTop ℝ≥0)))
    (hab : ∀ ω, a ω ≤ b ω) :
    ∃ f : PathLaws.elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂PathLaws.timeProbabilityMeasure T P,
        f.1 z = if hz : z.1 ≤ T then
          if (a z.2).1 < z.1 ∧ z.1 ≤ (b z.2).1 then
            φ.covariance ε (D z.2 ⟨z.1, hz⟩) else 0 else 0) ∧
      (fun ω => pathFunctionalJ φ ε (D ω) (a ω) ⟨b ω, hab ω⟩) =ᵐ[P]
        (PathLaws.brownianIntegralL2 hD 0 ⟨T, le_rfl⟩ f : Ω → ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_stopped_brownian_provider φ ε D d hD a b ha hb hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
