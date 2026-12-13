-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacStoppedProduct

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_stopped_product
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (x : EuclideanSpace ℝ ι)
    (p : Fin 2 → Fin 2 → ι) (hp : Function.Injective (Function.uncurry p))
    (r : Fin 2 → ℝ → ℝ) (hr : ∀ j, ContDiff ℝ 2 (r j))
    (hrbound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      |deriv (r j) z| + |deriv (deriv (r j)) z| ≤ C)
    (σ τ : Fin 2 → (ι → C(ℝ≥0, ℝ)) → Iic T)
    (hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0)))
    (hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0)))
    (hστ : ∀ j w, σ j w ≤ τ j w) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    let d := fun (j : Fin 2) (w : ι → C(ℝ≥0, ℝ)) =>
      (⟨fun v : Iic T =>
        (x + brownianVectorEval v.1 w) (p j 1) - (x + brownianVectorEval v.1 w) (p j 0),
        by
          change Continuous (fun v : Iic T =>
            (x (p j 1) + w (p j 1) v.1) - (x (p j 0) + w (p j 0) v.1))
          fun_prop⟩ : C(Iic T, ℝ))
    0 < Z ∧ Z ≠ ∞ ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧
    (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧
    (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure T)) ∧
    Integrable (feynmanKacWeight D T x) μ ∧
    ∃ U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι),
      (∀ w, ∀ u : Iic T, U w u =
        gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal)
          (x + brownianVectorEval u.1 w)) ∧
      (∀ u : Iic T, Measurable[ℱ u.1] (fun w => U w u)) ∧
      (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧
      ∃ hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q,
      ∃ (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
        (I : Fin 2 → Fin 2 → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
        (A M J : Fin 2 → (ι → C(ℝ≥0, ℝ)) → ℝ),
        (∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q,
          (f j).1 z = stoppedIntervalIntegrand
            (fun v w => deriv (r j)
              ((x + brownianVectorEval v w) (p j 1) -
                (x + brownianVectorEval v w) (p j 0))) (σ j) (τ j) z.1 z.2) ∧
        (∀ j k, IsContinuousBrownianIntegral hβ (p j k) (f j) (I j k)) ∧
        (∀ j w, M j w = I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w) ∧
        (∀ j w,
          Integrable (fun v : Iic T => deriv (r j) (d j w v) *
            (U w v (p j 1) - U w v (p j 0)))
            ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w}) ∧
          A j w = stoppedDriftFunctional ⟨r j, hr j⟩ (d j w)
            ⟨fun v => U w v (p j 1) - U w v (p j 0),
              ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 1)).comp (U w).continuous).sub
                ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 0)).comp (U w).continuous)⟩
            (σ j w) ⟨τ j w, hστ j w⟩) ∧
        (∀ j w,
          Integrable (fun v : Iic T => deriv (deriv (r j)) (d j w v))
            ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w}) ∧
          J j w = stoppedItoFunctional ⟨r j, hr j⟩ (d j w)
            (σ j w) ⟨τ j w, hστ j w⟩) ∧
        (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧ MemLp (J j) 2 Q) ∧
        (∀ᵐ w ∂Q, ∀ j, J j w = A j w + M j w) ∧
        (∀ j, Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧
        (∀ j,
          (∀ w, Integrable (fun v : Iic T => (deriv (r j) (d j w v)) ^ 2)
            ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w})) ∧
          Integrable (fun w => ∫ v : Iic T in {v | σ j w < v ∧ v ≤ τ j w},
            (deriv (r j) (d j w v)) ^ 2 ∂occupationTimeMeasure T) Q ∧
          Integrable (fun w => (M j w) ^ 2) Q ∧
          (∫ w, (M j w) ^ 2 ∂Q) =
            2 * ∫ w, (∫ v : Iic T in {v | σ j w < v ∧ v ≤ τ j w},
              (deriv (r j) (d j w v)) ^ 2 ∂occupationTimeMeasure T) ∂Q) ∧
        Integrable (fun w => M 0 w * M 1 w) Q ∧
        (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧
        Integrable (fun w => J 0 w * J 1 w) Q ∧
        Integrable (fun w => feynmanKacWeight D T x w * (J 0 w * J 1 w)) μ ∧
        Integrable (fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)) Q ∧
        (∫ w, feynmanKacWeight D T x w * (J 0 w * J 1 w) ∂μ) / Z.toReal =
          ∫ w, (A 0 w + M 0 w) * (A 1 w + M 1 w) ∂Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_stopped_product_provider μ ℱ T hT D hB x p hp r hr hrbound σ τ hσ hτ hστ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
