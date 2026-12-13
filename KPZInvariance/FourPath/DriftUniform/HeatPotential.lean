module

public import KPZInvariance.Frozen.BI.K11BDriftUniform.FourPathHeatTimeMeasure
public import KPZInvariance.Frozen.BI.K11BDriftUniform.FourPathHeatPotential
public import KPZInvariance.Frozen.BI.K11BDriftUniform.FourPathGradientSup
public import KPZInvariance.FourPath.DriftUniform.HeatConvolution
public import KPZInvariance.FourPath.DriftUniform.IntegralEstimates
public import PathLaws.Brownian.FeynmanKacRegularity.Continuity

@[expose] public section

/-! # Literal heat objects, weighted gradient supremum and potential bound, [BI-4.6] -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZInvariance

namespace DriftUniformAux

/-- The even covariance makes the potential invariant under simultaneous
reflection of all four coordinates; [BI-4.6]. -/
theorem potential_neg (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : EuclideanSpace ℝ (Fin 4)) :
    fourPathPotential φ ε (-y) = fourPathPotential φ ε y := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change φ.covariance ε (-y i - -y j) = φ.covariance ε (y i - y j)
  calc
    _ = φ.covariance ε (-(y i - y j)) := congrArg (φ.covariance ε) (by ring)
    _ = _ := (φ.covariance_properties_provider ε).2.1 _

end DriftUniformAux




/-- A spatial exponential bound proves finiteness of the weighted supremum
before the absorption argument of [BI-4.6]. -/
theorem fourPathGradientSup_le (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)})
    (B : ℝ) (hb : ∀ q, q ≤ T → ∀ x i,
      |fderiv ℝ (H.1 q) x (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
        B * Real.exp (2 * ∑ j : Fin 4, |x j|)) :
    fourPathGradientSup T H ≤ ENNReal.ofReal B := by
  refine iSup_le fun q => iSup_le fun x => iSup_le fun i => ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-(2 * ∑ j : Fin 4, |x j|)) *
        (B * Real.exp (2 * ∑ j : Fin 4, |x j|)) :=
      mul_le_mul_of_nonneg_left (hb q.1 q.2 x i) (Real.exp_pos _).le
    _ = B := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Each coordinate is bounded by the finite weighted supremum in [BI-4.6]. -/
theorem fourPathGradientSup_partial_le (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)})
    (hfin : fourPathGradientSup T H ≠ ∞)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |fderiv ℝ (H.1 q) x (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
      (fourPathGradientSup T H).toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) := by
  have hs : ENNReal.ofReal (Real.exp (-(2 * ∑ j : Fin 4, |x j|)) *
      |fderiv ℝ (H.1 q) x (EuclideanSpace.basisFun (Fin 4) ℝ i)|) ≤
      fourPathGradientSup T H :=
    le_iSup_of_le (⟨q, hq⟩ : Iic T) (le_iSup_of_le x (le_iSup_of_le i le_rfl))
  have hr := ENNReal.toReal_mono hfin hs
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))] at hr
  have hm := mul_le_mul_of_nonneg_right hr (Real.exp_pos (2 * ∑ j : Fin 4, |x j|)).le
  rw [mul_comm (Real.exp (-(2 * ∑ j : Fin 4, |x j|))) (|_|),
    mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one] at hm
  exact hm

/-- Finiteness of the weighted supremum gives the source's segment estimate,
without enlarging its coefficient; [BI-4.6]. -/
theorem fourPathGradientSup_segment_bound (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)})
    (hfin : fourPathGradientSup T H ≠ ∞)
    (q : ℝ≥0) (hq : q ≤ T) (x y : EuclideanSpace ℝ (Fin 4)) :
    |H.1 q y - H.1 q x| ≤
      (fourPathGradientSup T H).toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
        (∑ j : Fin 4, |y j - x j|) * Real.exp (2 * ∑ j : Fin 4, |y j - x j|) :=
  DriftUniformAux.weighted_segment_bound (H.1 q) (H.2 q hq) _ ENNReal.toReal_nonneg
    (fun x i => fourPathGradientSup_partial_le T H hfin q hq x i) x y

/-- Each coordinate derivative of `P_v Vε` has an absolutely integrable
time norm bounded uniformly in scale and start; [BI-4.6]. P8 supplies
the exact variance-two Gaussian derivative integral, including the zero
spatial displacement. The spatial integral is the derivative of the
literal heat convolution, not the integral of its absolute integrand. -/
theorem fourPath_heat_potential_gradient_time_bound_provider
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      (∀ (v : Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 4)),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensity v.1 v.2 z *
            fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
        fourPathHeatPotential φ ε v x ≠ ∞ ∧
        (fourPathHeatPotential φ ε v x).toReal =
          ∫ z : Fin 4 → ℝ,
            GaussianAnalysis.productGaussianDensity v.1 v.2 z *
              fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      (∀ v : Ioi (0 : ℝ), Differentiable ℝ
        (fun x => (fourPathHeatPotential φ ε v x).toReal)) ∧
      (∀ (v : Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
            fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
        fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          ∫ z : Fin 4 → ℝ,
            GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
              fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        Integrable (fun v : Ioi (0 : ℝ) =>
          |fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i)|) fourPathHeatTimeMeasure ∧
        (∫ v : Ioi (0 : ℝ),
          |fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i)| ∂fourPathHeatTimeMeasure) ≤ C := by
  refine ⟨3, by norm_num, ?_⟩
  intro ε hε
  have hreg (v : Ioi (0 : ℝ)) := DriftUniformAux.potential_heat_regular φ ε hε v
  -- Positivity and integrability identify the literal extended integral.
  have hguard (v : Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 4)) :
      Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensity v.1 v.2 z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)) ∧
      fourPathHeatPotential φ ε v x ≠ ∞ ∧
      (fourPathHeatPotential φ ε v x).toReal =
        ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v.1 v.2 z *
          fourPathPotential φ ε (x - WithLp.toLp 2 z) := by
    have hi := ((hreg v).2.1 x).1
    have hn (z : Fin 4 → ℝ) : 0 ≤ GaussianAnalysis.productGaussianDensity v.1 v.2 z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)
        (fourPathPotential_nonneg_provider φ ε hε _)
    have he : fourPathHeatPotential φ ε v x = ENNReal.ofReal
        (∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v.1 v.2 z *
          fourPathPotential φ ε (x - WithLp.toLp 2 z)) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)).symm
    exact ⟨hi, he ▸ ENNReal.ofReal_ne_top,
      he ▸ ENNReal.toReal_ofReal (integral_nonneg hn)⟩
  have hfun (v : Ioi (0 : ℝ)) :
      (fun y => (fourPathHeatPotential φ ε v y).toReal) =
        (fun y => ∫ z, fourPathPotential φ ε (y + z)
          ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) :=
    funext fun y => (hguard v y).2.2.trans ((hreg v).2.1 y).2
  refine ⟨hguard, ?_, ?_, ?_⟩
  · intro v
    rw [hfun v]
    exact (hreg v).2.2.1
  · intro v x i
    rw [hfun v]
    exact (hreg v).2.2.2 x i
  -- Each pair costs one half in positive time, so six pairs cost three.
  intro x i
  have ht := DriftUniformAux.potential_heat_partial_time_bound φ ε hε x i
  have he (v : Ioi (0 : ℝ)) := congrArg
    (fun f : EuclideanSpace ℝ (Fin 4) → ℝ =>
      |fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)|) (hfun v)
  refine ⟨ht.2.1.congr (ae_of_all _ fun v => (he v).symm), ?_⟩
  exact (integral_congr_ae (ae_of_all _ he)).trans_le ht.2.2

/-- The logarithmic differential bound first makes the weighted supremum
finite, as required before the absorption argument of [BI-4.6]. -/
theorem fourPathGradientSup_finite (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)})
    (B : ℝ) (hb : ∀ q, q ≤ T → ∀ x,
      ‖fderiv ℝ (H.1 q) x‖ ≤ B * Real.exp (2 * ∑ j : Fin 4, |x j|)) :
    fourPathGradientSup T H ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (fourPathGradientSup_le T H B ?_) ENNReal.ofReal_lt_top
  intro q hq x i
  have hn := (fderiv ℝ (H.1 q) x).le_opNorm (EuclideanSpace.basisFun (Fin 4) ℝ i)
  rw [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs] at hn
  exact hn.trans (hb q hq x)

/-- A coordinate estimate bounds the real value of the weighted supremum;
this is the final supremum step of the bootstrap in [BI-4.6]. -/
theorem fourPathGradientSup_toReal_le (T : ℝ≥0)
    (H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
      ∀ q, q ≤ T → Differentiable ℝ (f q)})
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ q, q ≤ T → ∀ x i,
      |fderiv ℝ (H.1 q) x (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
        B * Real.exp (2 * ∑ j : Fin 4, |x j|)) :
    (fourPathGradientSup T H).toReal ≤ B := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (fourPathGradientSup_le T H B hb)
  rwa [ENNReal.toReal_ofReal hB] at h

end KPZInvariance
