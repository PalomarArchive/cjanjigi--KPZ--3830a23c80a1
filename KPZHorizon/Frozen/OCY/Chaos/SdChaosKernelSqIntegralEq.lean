-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProduct
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
import KPZHorizon.Provider.OCY.Chaos.SdChaosKernelSqIntegralEq

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem sdChaosKernel_sq_integral_eq (k : ℕ) (hk : 1 ≤ k)
    (mn : LevelInterval) (xy : OrderedEndpoints) :
    Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
    (∀ nv : levelSimplex k mn.1.1 mn.1.2,
      Integrable (poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv)
        (PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2)) ∧
    Summable (fun nv : levelSimplex k mn.1.1 mn.1.2 =>
      ∫ yv, poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv yv
        ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2) ∧
    (∫ z, sdChaosKernel k mn xy z ^ 2
      ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) =
      ∑' nv : levelSimplex k mn.1.1 mn.1.2,
        ∫ yv, poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv yv
          ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sdChaosKernel_sq_integral_eq_provider k hk mn xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
