-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.DriftUniform.GradientBootstrap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_gradient_bootstrap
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
          let H := fun q x => (PathLaws.feynmanKac μ D q x).toReal
          (∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            (∀ w, Integrable
              (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
              (PathLaws.occupationTimeMeasure q)) ∧
            Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
            PathLaws.feynmanKac μ D q x ≠ ∞ ∧
            1 ≤ H q x ∧ H q x ≤ C * Real.exp (2 * ∑ i : Fin 4, |x i|)) ∧
          ∃ hH : ∀ q, q ≤ T → Differentiable ℝ (H q),
            let M := fourPathGradientSup T ⟨H, hH⟩
            M ≠ ∞ ∧
            (∀ q : ℝ≥0, q ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 4),
              |H q y - H q x| ≤ M.toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
                (∑ j : Fin 4, |y j - x j|) *
                Real.exp (2 * ∑ j : Fin 4, |y j - x j|)) ∧
            ∀ δ : ℝ≥0, 0 < δ → δ ≤ T →
              (∀ q : ℝ≥0, q ≤ T → ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
                let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                  |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
                    fourPathPotential φ ε (x - WithLp.toLp 2 z) *
                    |H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) -
                      H (q - v.1.toNNReal) x|
                (∀ v : Ioi (0 : ℝ), v.1 ≤ ((min q δ : ℝ≥0) : ℝ) →
                  Integrable (B v)) ∧
                IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
                  {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)} fourPathHeatTimeMeasure ∧
                (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)},
                  (∫ z, B v z) ∂fourPathHeatTimeMeasure) ≤
                    C * M.toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
                      Real.sqrt (δ : ℝ)) ∧
              M.toReal ≤ C * (1 + Real.log ((T : ℝ) / (δ : ℝ))) +
                C * Real.sqrt (δ : ℝ) * M.toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_gradient_bootstrap_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
