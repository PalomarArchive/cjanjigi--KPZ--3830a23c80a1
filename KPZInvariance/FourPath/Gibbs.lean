module

public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathPair
public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathDifference
public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathDensityProcess
public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathLogDrift
public import KPZInvariance.Frozen.BI.K10Gibbs.FourPathDriftDifference
public import KPZInvariance.FourPath.SmoothData
public import KPZInvariance.Cancellation.PathFunctional
public import PathLaws.Brownian.FeynmanKacStoppedProduct

@[expose] public section

/-! # Four-path Gibbs law and stopped product

Specialization of the smooth Feynman–Kac stopped product to the repaired
four-path coefficients, [BI-4.5].
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace KPZInvariance

/-! ### Pair coordinates and continuous differences, [BI-4.5] -/


example (j k : Fin 2) : (fourPathPair j k).val = 2 * j.val + k.val := rfl


example {T : ℝ≥0} (x : EuclideanSpace ℝ (Fin 4))
    (w : Fin 4 → C(ℝ≥0, ℝ)) (j : Fin 2) (v : Iic T) :
    fourPathDifference x w j v =
      (x (fourPathPair j 1) + w (fourPathPair j 1) v.1) -
        (x (fourPathPair j 0) + w (fourPathPair j 0) v.1) := rfl

/-! ### The source density and drift, [BI-4.5] -/


example (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (T : {t : ℝ≥0 // ∀ q : Iic t, ∀ y : EuclideanSpace ℝ (Fin 4),
      0 < PathLaws.feynmanKac μ D q.1 y ∧ PathLaws.feynmanKac μ D q.1 y ≠ ∞})
    (x : EuclideanSpace ℝ (Fin 4)) (u : Iic T.1) (w : Fin 4 → C(ℝ≥0, ℝ)) :
    Integrable (fun v : Iic u.1 => D.potential (x + PathLaws.brownianVectorEval v.1 w))
      (PathLaws.occupationTimeMeasure u.1) ∧
    fourPathDensityProcess μ D T x u w =
      Real.exp (∫ v : Iic u.1, D.potential (x + PathLaws.brownianVectorEval v.1 w)
        ∂PathLaws.occupationTimeMeasure u.1) *
        (PathLaws.feynmanKac μ D (T.1 - u.1) (x + PathLaws.brownianVectorEval u.1 w)).toReal /
          (PathLaws.feynmanKac μ D T.1 x).toReal := by
  have hc : Continuous (fun v : Iic u.1 =>
      D.potential (x + PathLaws.brownianVectorEval v.1 w)) := by
    apply D.potential.continuous.comp
    change Continuous (fun v : Iic u.1 => x + WithLp.toLp 2 (fun i => w i v.1))
    fun_prop
  exact ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), rfl⟩


example (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (q : {r : ℝ≥0 // ∀ y : EuclideanSpace ℝ (Fin 4),
      0 < PathLaws.feynmanKac μ D r y ∧ PathLaws.feynmanKac μ D r y ≠ ∞})
    (x : EuclideanSpace ℝ (Fin 4)) :
    fourPathLogDrift μ D q x =
      gradient (fun y => Real.log (PathLaws.feynmanKac μ D q.1 y).toReal) x := rfl


example {T : ℝ≥0} (U : C(Iic T, EuclideanSpace ℝ (Fin 4))) (j : Fin 2) (v : Iic T) :
    fourPathDriftDifference U j v = U v (fourPathPair j 1) - U v (fourPathPair j 0) := rfl

/-- Unfolding the approved drift functional gives the literal A_j integrand
Rε(d_v) u_j(v), since rε' = Rε; [BI-4.5]. -/
example (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (d : C(Iic T, ℝ)) (U : C(Iic T, EuclideanSpace ℝ (Fin 4))) (j : Fin 2)
    (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} :=
      ⟨φ.covariancePrimitive ε,
        (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
    Integrable (fun v : Iic T => φ.covariance ε (d v) * fourPathDriftDifference U j v)
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) ∧
    PathLaws.stoppedDriftFunctional r d (fourPathDriftDifference U j) a b =
      ∫ v : Iic T in Ioc a b.1, φ.covariance ε (d v) *
        (U v (fourPathPair j 1) - U v (fourPathPair j 0))
          ∂PathLaws.occupationTimeMeasure T := by
  have hc : Continuous (fun v : Iic T =>
      φ.covariance ε (d v) * fourPathDriftDifference U j v) :=
    ((φ.covariance_properties_provider ε).1.continuous.comp d.continuous).mul
      (fourPathDriftDifference U j).continuous
  refine ⟨(hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict, ?_⟩
  have hr : deriv (φ.covariancePrimitive ε) = φ.covariance ε :=
    funext (fun z => ((φ.covariancePrimitive_properties_provider ε).2.2.2.1 z).deriv)
  change (∫ v : Iic T in {v | a < v ∧ v ≤ b.1},
    deriv (φ.covariancePrimitive ε) (d v) * fourPathDriftDifference U j v
      ∂PathLaws.occupationTimeMeasure T) = _
  rw [hr]
  rfl

/-! ### The same literal J under the tilt, [BI-4.5] -/

/-- P19's variance-two stopped functional at the primitive rε is precisely
K7A's J, pathwise for every ordered interval. The time integrands are
integrable, and the coefficient of Rε' is one; [BI-3.4], [BI-4.5]. -/
theorem pathFunctionalJ_eq_stoppedItoFunctional_provider
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    {T : ℝ≥0} (d : C(Iic T, ℝ)) (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} :=
      ⟨φ.covariancePrimitive ε,
        (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
    Integrable (fun v : Iic T => deriv (φ.covariance ε) (d v))
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) ∧
    Integrable (fun v : Iic T => deriv (deriv r.1) (d v))
      ((PathLaws.occupationTimeMeasure T).restrict {v | a < v ∧ v ≤ b.1}) ∧
    pathFunctionalJ φ ε d a b = PathLaws.stoppedItoFunctional r d a b := by
  -- The primitive derivative is exactly the covariance kernel.
  have hr : deriv (φ.covariancePrimitive ε) = φ.covariance ε :=
    funext (fun z => ((φ.covariancePrimitive_properties_provider ε).2.2.2.1 z).deriv)
  dsimp only
  refine ⟨pathFunctionalJ_integrable_provider φ ε d a b, ?_, ?_⟩
  · simpa only [hr, Set.Ioc] using pathFunctionalJ_integrable_provider φ ε d a b
  · unfold pathFunctionalJ PathLaws.stoppedItoFunctional
    rw [hr]
    rfl

/-! ### Gibbs density and stopped product, [BI-4.5] -/

/-- The repaired four-path specialization of P17 and P19: H is finite,
at least one, and solves the endpoint-inclusive heat equation; its explicit
Gibbs density is a true conditional-expectation martingale. The corrected
coordinates are standard Brownian motion in the specified full filtration.
For any ordered bounded stops, the same literal J is A+M, with L² terms,
variance-two isometry and zero cross expectation for the disjoint pairs.
The normalized weighted product is the expression consumed by K13 after
K9B identifies its numerator with the noise second moment; [BI-4.5].
All smooth-data bounds, positive finite guards and integral-domain membership
are conclusions. No boundedness of exp(Gε) or independence of the two
stochastic integrals is assumed. -/
theorem fourPath_gibbs_stopped_product_provider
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
                Z.toReal = ∫ w, (A 0 w + M 0 w) * (A 1 w + M 1 w) ∂Q := by
  classical
  -- K9A supplies the smooth coefficients with the prescribed growth constants.
  obtain ⟨D, hV, hG, hIntercept, hRate⟩ :=
    exists_fourPath_smooth_data φ ε hε
  refine ⟨D, hV, hG, hIntercept, hRate, ?_⟩
  intro μ ℱ T hT hB
  -- P17 gives the positive finite profile and the closed-slab heat equation.
  obtain ⟨hpos, H, hH, hreg, hinit⟩ :=
    PathLaws.feynmanKac_pde_closed_slab_provider μ ℱ T hT D hB
  have hProfile := fun (q : Iic T) y => hpos q.1 q.2 y
  refine ⟨hProfile, ?_, ?_, ?_⟩
  · intro q y
    obtain ⟨hi, _, hp, hf, he⟩ :=
      PathLaws.feynmanKac_integrable_pos_provider μ ℱ T D hB q.1 q.2 y
    have hl := (PathLaws.one_le_feynmanKac_provider μ ℱ T D hB
      (fun y => by rw [hV]; exact fourPathPotential_nonneg_provider φ ε hε y)
      (fun y => by rw [hG]; exact (fourPathTerminalLog_growth_provider φ ε hε y).1)
      q.1 q.2 y).2
    exact ⟨PathLaws.feynmanKac_time_integrable_provider D q.1 y, hi, hp, hf, hl, he⟩
  · refine ⟨H, fun q y => hH q.1 q.2 y, ?_, ?_⟩
    · simpa only [hV] using hreg
    · simpa only [hG] using hinit
  intro x
  -- P19 realizes the density martingale and the corrected Brownian motion.
  obtain ⟨hZ, _, _, _, _, _, hρ, hρone, hQ, hμQ, hQμ,
    L, U, hL, hU, hmeas, hmart, hmean, hLpos, _, hUint, hβ⟩ :=
    PathLaws.feynmanKac_density_and_brownian_provider μ ℱ T hT D hB x
  refine ⟨hZ, hρ, hρone, hQ, hμQ, hQμ, L, U, hL, hU,
    hmeas, hmart, hmean, hLpos, hUint, hβ, ?_⟩
  intro σ τ hσ hτ hστ
  -- The two ordered coordinate pairs are disjoint.
  have hpair : Function.Injective (Function.uncurry fourPathPair) := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp only [Function.uncurry, fourPathPair] at hv
    have ha := a.1.isLt
    have hb := b.1.isLt
    have hc := a.2.isLt
    have hd := b.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> omega
  let Q := PathLaws.feynmanKacTilt μ D T ⟨x, hZ⟩
  let : IsProbabilityMeasure Q := hQ
  let B := fun (u : Iic T) (w : Fin 4 → C(ℝ≥0, ℝ)) =>
    PathLaws.brownianVectorEval u.1 w
  let d := fun j w => fourPathDifference (T := T) x w j
  let r : {g : ℝ → ℝ // ContDiff ℝ 2 g} :=
    ⟨φ.covariancePrimitive ε,
      (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
  let A := fun j w => PathLaws.stoppedDriftFunctional r (d j w)
    (fourPathDriftDifference (U w) j) (σ j w) ⟨τ j w, hστ j w⟩
  let J := fun j w => pathFunctionalJ φ ε (d j w) (σ j w) ⟨τ j w, hστ j w⟩
  have hr : deriv (φ.covariancePrimitive ε) = φ.covariance ε :=
    funext (fun z => ((φ.covariancePrimitive_properties_provider ε).2.2.2.1 z).deriv)
  have hr' : deriv r.1 = φ.covariance ε := hr
  -- Use the same density, drift and Brownian witnesses for the stopped integrals.
  let H := fun (j : Fin 2) (v : ℝ≥0) (w : Fin 4 → C(ℝ≥0, ℝ)) => φ.covariance ε
    ((x + PathLaws.brownianVectorEval v w) (fourPathPair j 1) -
      (x + PathLaws.brownianVectorEval v w) (fourPathPair j 0))
  have hkernel j : Continuous (fun y : EuclideanSpace ℝ (Fin 4) =>
      φ.covariance ε ((x + y) (fourPathPair j 1) - (x + y) (fourPathPair j 0))) :=
    (φ.covariance_properties_provider ε).1.continuous.comp (by fun_prop)
  have hHc j w : Continuous (fun u : Iic T => H j u.1 w) :=
    (hkernel j).comp (PathLaws.FeynmanKacRegularityAux.vectorPathOn T w).continuous
  have hH j : PathLaws.IsContinuousAdaptedOn ℱ T Q (H j) :=
    ⟨fun u => (hkernel j).measurable.comp (hB.adapted u),
      Filter.Eventually.of_forall (hHc j)⟩
  have hc : HasCompactSupport (φ.covariance ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (φ.covariance_properties_provider ε).2.2.2.1
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (φ.covariance_properties_provider ε).1.continuous
  have hbound j (u : Iic T) w : |H j u.1 w| ≤ |C| :=
    (hC _).trans (le_abs_self C)
  obtain ⟨f, I, hf, hI, _⟩ := PathLaws.exists_stopped_pair_integrals hβ
    fourPathPair H hH |C| (abs_nonneg C) hbound σ τ hσ hτ
  let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
  have hUa u : Measurable[ℱ u.1] (fun w => U w u) := (hmeas u).2
  have hHnative j (u : Iic T) w : H j u.1 w = deriv r.1 (d j w u) := by
    rw [show r.1 = φ.covariancePrimitive ε from rfl, hr]
    rfl
  have hpair_ne j : fourPathPair j 1 ≠ fourPathPair j 0 := by
    intro he
    exact (by decide : (1 : Fin 2) ≠ 0)
      (congrArg Prod.snd (hpair (a₁ := (j, 1)) (a₂ := (j, 0)) he))
  -- Stopped Itô identifies the literal J as A+M before calculating moments.
  have hstopped j := PathLaws.stopped_ito_difference_of_bounded_integrand B
    (fun w => (PathLaws.FeynmanKacRegularityAux.vectorPathOn T w).continuous)
    U hUa hβ r.1 r.2 (x (fourPathPair j 1) - x (fourPathPair j 0))
    (fourPathPair j 1) (fourPathPair j 0) (hpair_ne j) (d j)
    (fun w u => by
      change (x (fourPathPair j 1) + B u w (fourPathPair j 1)) -
        (x (fourPathPair j 0) + B u w (fourPathPair j 0)) = _
      ring)
    (H j) (hH j) (hHnative j) |C| (abs_nonneg C) (hbound j)
    (σ j) (τ j) (hσ j) (hτ j) (hστ j) (f j) (hf j) (I j 1) (I j 0) (hI j 1) (hI j 0)
  have hdecomp j : ∀ᵐ w ∂Q, J j w = A j w + M j w := by
    filter_upwards [(hstopped j).2] with w hw
    rw [show J j w = PathLaws.stoppedItoFunctional r (d j w)
      (σ j w) ⟨τ j w, hστ j w⟩ from
        (pathFunctionalJ_eq_stoppedItoFunctional_provider φ ε _ _ _).2.2]
    exact hw
  -- Assemble the same drift and stopped integral versions as in the general provider.
  obtain ⟨CU, hCU, hbU⟩ := PathLaws.feynmanKac_log_gradient_coordinate_bound μ ℱ T D hB
  have hUbound w u i : |U w u i| ≤ CU := by rw [hU]; exact hbU _ tsub_le_self _ i
  obtain ⟨hAint, hLp, hMmean, hsq, hMM, hMMzero, hJJ, hAM, hproduct⟩ :=
    PathLaws.stopped_pair_moments_of_decomposition hβ fourPathPair hpair U hUa
      CU hCU hUbound H hH hHc (fun _ => |C|) (fun _ => abs_nonneg C) hbound
      σ τ hσ hτ f I hf hI A J (fun j w => by
        unfold A PathLaws.stoppedDriftFunctional
        simp only [hr']
        rfl) hdecomp
  have hweighted := PathLaws.feynmanKacTilt_integral μ ℱ T D hB ⟨x, hZ⟩
    (fun w => J 0 w * J 1 w) hJJ
  refine ⟨f, I, M, hf, hI, fun _ _ => rfl, hAint, ?_, hLp, ae_all_iff.mpr hdecomp,
    hMmean, hsq, hMM, hMMzero, hJJ, hweighted.1, hAM, hweighted.2.trans hproduct⟩
  intro j w
  simpa only [hr', Set.Ioc] using ((hstopped j).1 w).1

end KPZInvariance
