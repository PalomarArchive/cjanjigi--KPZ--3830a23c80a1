module

public import KPZHorizon.OCY.ChaosVariance

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `OCYchaos`: the deterministic chaos kernel identity. -/
theorem sdChaosKernel_sq_integral_eq_provider (k : ℕ) (hk : 1 ≤ k)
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
  ChaosBound.kernel_sq_integral k hk mn xy

end KPZHorizon

end
