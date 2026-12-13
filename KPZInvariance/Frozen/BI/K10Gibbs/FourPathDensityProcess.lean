module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKac
public import PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorEval
public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathDensityProcess
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (T : {t : ℝ≥0 // ∀ q : Iic t, ∀ y : EuclideanSpace ℝ (Fin 4),
      0 < PathLaws.feynmanKac μ D q.1 y ∧ PathLaws.feynmanKac μ D q.1 y ≠ ∞})
    (x : EuclideanSpace ℝ (Fin 4)) (u : Iic T.1) (w : Fin 4 → C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (∫ v : Iic u.1, D.potential (x + PathLaws.brownianVectorEval v.1 w)
    ∂PathLaws.occupationTimeMeasure u.1) *
    (PathLaws.feynmanKac μ D (T.1 - u.1) (x + PathLaws.brownianVectorEval u.1 w)).toReal /
      (PathLaws.feynmanKac μ D T.1 x).toReal

end KPZInvariance

end
