-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftHeat

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_logarithmic_gradient_bound
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0
            (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T
            (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          ∀ q : ℝ≥0, q ≤ T →
            ContDiff ℝ 2 (fun y => (PathLaws.feynmanKac μ D q y).toReal) ∧
            ∀ x : EuclideanSpace ℝ (Fin 4),
              (∀ w, Integrable
                (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
                (PathLaws.occupationTimeMeasure q)) ∧
              Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
              PathLaws.feynmanKac μ D q x ≠ ∞ ∧
              (PathLaws.feynmanKac μ D q x).toReal =
                ∫ w, PathLaws.feynmanKacWeight D q x w ∂μ ∧
              1 ≤ (PathLaws.feynmanKac μ D q x).toReal ∧
              (PathLaws.feynmanKac μ D q x).toReal ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) ∧
              ‖fderiv ℝ (fun y => (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) *
                  (1 + |Real.log (ε : ℝ)|) ∧
              ‖gradient (fun y => Real.log (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) *
                  (1 + |Real.log (ε : ℝ)|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_logarithmic_gradient_bound_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
