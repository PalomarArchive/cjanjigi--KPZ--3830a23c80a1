-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.FeynmanKacStoppedProduct

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem feynmanKac_density_and_brownian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    0 < Z ∧ Z ≠ ∞ ∧
    (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧
    (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure T)) ∧
    Integrable (feynmanKacWeight D T x) μ ∧ Integrable ρ μ ∧
    (∫ w, ρ w ∂μ) = 1 ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧
    ∃ (L : Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
      (U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι)),
      (∀ w, ∀ u : Iic T,
        Integrable (fun v : Iic u.1 => D.potential (x + brownianVectorEval v.1 w))
          (occupationTimeMeasure u.1) ∧
        L u w = Real.exp (∫ v : Iic u.1,
          D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
          (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal) ∧
      (∀ w, ∀ u : Iic T, U w u =
        gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal)
          (x + brownianVectorEval u.1 w)) ∧
      (∀ u : Iic T, Measurable[ℱ u.1] (L u) ∧
        Measurable[ℱ u.1] (fun w => U w u)) ∧
      Martingale L (finiteHorizonFiltration ℱ T) μ ∧
      (∀ u : Iic T, MemLp (L u) 2 μ ∧ Integrable (L u) μ ∧
        (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) ∧
      (∀ᵐ w ∂μ, ∀ u : Iic T, 0 < L u w) ∧
      (∃ (f : ι → elementaryIntegralDomain ℱ T μ)
        (I : ι → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ),
        (∀ i, ∀ᵐ z ∂timeProbabilityMeasure T μ, ∀ hz : z.1 ≤ T,
          (f i).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ∧
        (∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) ∧
        (∀ᵐ w ∂μ, ∀ u : Iic T, L u w = 1 + ∑ i, I i u w)) ∧
      (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧
      IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.feynmanKac_density_and_brownian_provider μ ℱ T hT D hB x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
