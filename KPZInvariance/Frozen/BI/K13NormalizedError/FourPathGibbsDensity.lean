module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKac

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathGibbsDensity
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (T : ℝ≥0) (x : {y : EuclideanSpace ℝ (Fin 4) //
      0 < PathLaws.feynmanKac μ D T y ∧ PathLaws.feynmanKac μ D T y ≠ ∞})
    (w : Fin 4 → C(ℝ≥0, ℝ)) : ℝ :=
  PathLaws.feynmanKacWeight D T x.1 w / (PathLaws.feynmanKac μ D T x.1).toReal

end KPZInvariance

end
