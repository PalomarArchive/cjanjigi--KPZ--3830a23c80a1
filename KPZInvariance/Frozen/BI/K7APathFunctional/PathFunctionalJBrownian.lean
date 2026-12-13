-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.PathFunctional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem pathFunctionalJ_brownian (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (D : Ω → C(Iic T, ℝ)) (d : ℝ)
    (hD : PathLaws.IsBrownianVectorOn ℱ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => D ω u - d)) P) :
    ∃ (f : PathLaws.elementaryIntegralDomain ℱ T P) (I : Iic T → Ω → ℝ),
      (∀ᵐ z ∂PathLaws.timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.1 z = φ.covariance ε (D z.2 ⟨z.1, hz⟩)) ∧
      PathLaws.IsContinuousBrownianIntegral hD 0 f I ∧
      PathLaws.IsLocalBrownianIntegral hD 0 (fun u ω => φ.covariance ε (D ω u)) I ∧
      (∀ u : Iic T, MemLp (I u) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ (a b : Iic T) (hab : a ≤ b),
        pathFunctionalJ φ ε (D ω) a ⟨b, hab⟩ = I b ω - I a ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.pathFunctionalJ_brownian_provider φ ε D d hD
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
