-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.PoissonHeat.PN
public import GreensCDRP.Frozen.Assumptions.HeatKernel
import KPZHorizon.Provider.OCY.PoissonHeat.IntegralExpAbsMulPNPowTendsto

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace KPZHorizon

theorem integral_exp_abs_mul_pN_pow_tendsto (t y α : ℝ) (ht : 0 < t)
    (hα : 0 < α) (M : ℕ) (hM : 1 ≤ M) :
    Integrable (fun x : ℝ => Real.exp (α * |x|) * GreensCDRP.heat t (y - x) ^ M) ∧
      (∀ᶠ N : ℕ+ in atTop,
        0 < (M : ℝ) - α / Real.sqrt (N : ℝ) ∧
          IntegrableOn (fun x : ℝ => Real.exp (α * |x|) * pN N t y 0 x ^ M)
            (Set.Iic (t * Real.sqrt (N : ℝ) + y))) ∧
      Tendsto (fun N : ℕ+ =>
        ∫ x in Set.Iic (t * Real.sqrt (N : ℝ) + y),
          Real.exp (α * |x|) * pN N t y 0 x ^ M) atTop
        (𝓝 (∫ x : ℝ, Real.exp (α * |x|) * GreensCDRP.heat t (y - x) ^ M)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.integral_exp_abs_mul_pN_pow_tendsto_provider t y α ht hα M hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
