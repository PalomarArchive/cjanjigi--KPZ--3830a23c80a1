-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.FourPath.Gibbs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

theorem fourPath_gibbs_stopped_product
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : (ε : ℝ) ≤ 1) :
    ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
      (∀ y, D.potential y = fourPathPotential φ ε y) ∧
      (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
      D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
      ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
        (ℱ : Filtration ℝ≥0
          (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ))))
        (T : ℝ≥0), 0 < T →
        PathLaws.IsBrownianVectorOn ℱ 1 T
          (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
        ∃ hProfile : ∀ q : Iic T, ∀ y : EuclideanSpace ℝ (Fin 4),
          0 < PathLaws.feynmanKac μ D q.1 y ∧ PathLaws.feynmanKac μ D q.1 y ≠ ∞,
        (∀ q : Iic T, ∀ y : EuclideanSpace ℝ (Fin 4),
          (∀ w, Integrable
            (fun v : Iic q.1 => D.potential (y + PathLaws.brownianVectorEval v.1 w))
            (PathLaws.occupationTimeMeasure q.1)) ∧
          Integrable (PathLaws.feynmanKacWeight D q.1 y) μ ∧
          0 < PathLaws.feynmanKac μ D q.1 y ∧
          PathLaws.feynmanKac μ D q.1 y ≠ ∞ ∧
          1 ≤ (PathLaws.feynmanKac μ D q.1 y).toReal ∧
          (PathLaws.feynmanKac μ D q.1 y).toReal =
            ∫ w, PathLaws.feynmanKacWeight D q.1 y w ∂μ) ∧
        (∃ H : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ,
          (∀ q : Iic T, ∀ y, H q.1 y = (PathLaws.feynmanKac μ D q.1 y).toReal) ∧
          PathLaws.IsC12OnClosedSlab T H (fun q y =>
            (1 / 2 : ℝ) * Laplacian.laplacian (H q) y +
              fourPathPotential φ ε y * H q y) ∧
          (∀ y, H 0 y = Real.exp (fourPathTerminalLog φ ε y))) ∧
        ∀ x : EuclideanSpace ℝ (Fin 4),
        let Z := PathLaws.feynmanKac μ D T x
        ∃ hZ : 0 < Z ∧ Z ≠ ∞,
        let ρ := fun w => PathLaws.feynmanKacWeight D T x w / Z.toReal
        let Q := PathLaws.feynmanKacTilt μ D T ⟨x, hZ⟩
        Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧
        IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧
        ∃ (L : Iic T → (Fin 4 → C(ℝ≥0, ℝ)) → ℝ)
          (U : (Fin 4 → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ (Fin 4))),
          (∀ w, ∀ u : Iic T,
            Integrable (fun v : Iic u.1 =>
              D.potential (x + PathLaws.brownianVectorEval v.1 w))
              (PathLaws.occupationTimeMeasure u.1) ∧
            L u w = fourPathDensityProcess μ D ⟨T, hProfile⟩ x u w) ∧
          (∀ w, ∀ u : Iic T, U w u =
            fourPathLogDrift μ D ⟨T - u.1, hProfile ⟨T - u.1, by
              change T - u.1 ≤ T
              exact tsub_le_self⟩⟩
              (x + PathLaws.brownianVectorEval u.1 w)) ∧
          (∀ u : Iic T, Measurable[ℱ u.1] (L u) ∧
            Measurable[ℱ u.1] (fun w => U w u)) ∧
          Martingale L (PathLaws.finiteHorizonFiltration ℱ T) μ ∧
          (∀ u : Iic T, MemLp (L u) 2 μ ∧ Integrable (L u) μ ∧
            (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) ∧
          (∀ᵐ w ∂μ, ∀ u : Iic T, 0 < L u w) ∧
          (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
            ((PathLaws.occupationTimeMeasure T).restrict {v | v ≤ u})) ∧
          ∃ hβ : PathLaws.IsBrownianVectorOn ℱ (1 : Matrix (Fin 4) (Fin 4) ℝ) T
            (PathLaws.driftCorrectedProcess
              (fun u w => PathLaws.brownianVectorEval u.1 w) U) Q,
          ∀ (σ τ : Fin 2 → (Fin 4 → C(ℝ≥0, ℝ)) → Iic T),
            (∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0))) →
            (∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0))) →
            ∀ hστ : ∀ j w, σ j w ≤ τ j w,
            let d := fun j w => fourPathDifference (T := T) x w j
            let J := fun j w => pathFunctionalJ φ ε (d j w)
              (σ j w) ⟨τ j w, hστ j w⟩
            let r : {g : ℝ → ℝ // ContDiff ℝ 2 g} :=
              ⟨φ.covariancePrimitive ε,
                (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
            let A := fun j w => PathLaws.stoppedDriftFunctional r (d j w)
              (fourPathDriftDifference (U w) j) (σ j w) ⟨τ j w, hστ j w⟩
            ∃ (f : Fin 2 → PathLaws.elementaryIntegralDomain ℱ T Q)
              (I : Fin 2 → Fin 2 → Iic T → (Fin 4 → C(ℝ≥0, ℝ)) → ℝ)
              (M : Fin 2 → (Fin 4 → C(ℝ≥0, ℝ)) → ℝ),
              (∀ j, ∀ᵐ z ∂PathLaws.timeProbabilityMeasure T Q,
                (f j).1 z = PathLaws.stoppedIntervalIntegrand
                  (fun v w => φ.covariance ε
                    ((x + PathLaws.brownianVectorEval v w) (fourPathPair j 1) -
                      (x + PathLaws.brownianVectorEval v w) (fourPathPair j 0)))
                  (σ j) (τ j) z.1 z.2) ∧
              (∀ j k, PathLaws.IsContinuousBrownianIntegral hβ
                (fourPathPair j k) (f j) (I j k)) ∧
              (∀ j w, M j w = I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w) ∧
              (∀ j w, Integrable (fun v : Iic T =>
                φ.covariance ε (d j w v) *
                  (U w v (fourPathPair j 1) - U w v (fourPathPair j 0)))
                ((PathLaws.occupationTimeMeasure T).restrict (Ioc (σ j w) (τ j w)))) ∧
              (∀ j w, Integrable (fun v : Iic T => deriv (φ.covariance ε) (d j w v))
                ((PathLaws.occupationTimeMeasure T).restrict (Ioc (σ j w) (τ j w)))) ∧
              (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧ MemLp (J j) 2 Q) ∧
              (∀ᵐ w ∂Q, ∀ j, J j w = A j w + M j w) ∧
              (∀ j, Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧
              (∀ j,
                (∀ w, Integrable (fun v : Iic T => (φ.covariance ε (d j w v)) ^ 2)
                  ((PathLaws.occupationTimeMeasure T).restrict
                    (Ioc (σ j w) (τ j w)))) ∧
                Integrable (fun w => ∫ v : Iic T in Ioc (σ j w) (τ j w),
                  (φ.covariance ε (d j w v)) ^ 2 ∂PathLaws.occupationTimeMeasure T) Q ∧
                Integrable (fun w => (M j w) ^ 2) Q ∧
                (∫ w, (M j w) ^ 2 ∂Q) =
                  2 * ∫ w, (∫ v : Iic T in Ioc (σ j w) (τ j w),
                    (φ.covariance ε (d j w v)) ^ 2
                      ∂PathLaws.occupationTimeMeasure T) ∂Q) ∧
              Integrable (fun w => M 0 w * M 1 w) Q ∧
              (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧
              Integrable (fun w => J 0 w * J 1 w) Q ∧
              Integrable (fun w => PathLaws.feynmanKacWeight D T x w *
                (J 0 w * J 1 w)) μ ∧
              Integrable (fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)) Q ∧
              (∫ w, PathLaws.feynmanKacWeight D T x w * (J 0 w * J 1 w) ∂μ) /
                Z.toReal = ∫ w, (A 0 w + M 0 w) * (A 1 w + M 1 w) ∂Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_gibbs_stopped_product_provider φ ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
