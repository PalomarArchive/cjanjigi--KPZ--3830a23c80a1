module

public import PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKac
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathLogDrift
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (q : {r : ℝ≥0 // ∀ y : EuclideanSpace ℝ (Fin 4),
      0 < PathLaws.feynmanKac μ D r y ∧ PathLaws.feynmanKac μ D r y ≠ ∞})
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  gradient (fun y => Real.log (PathLaws.feynmanKac μ D q.1 y).toReal) x

end KPZInvariance

end
