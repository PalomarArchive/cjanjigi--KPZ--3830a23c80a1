module

public import KPZInvariance.Frozen.BI.K7APathFunctional.PathDifference
public import KPZInvariance.Frozen.BI.K7APathFunctional.CovarianceDerivativeSupNorm
public import KPZInvariance.Frozen.BI.K7APathFunctional.PathFunctionalJ
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KPZInvariance.Setting
public import KPZInvariance.Mollified.PathKernels
public import PathLaws.StochasticIntegral.L2
public import PathLaws.StochasticIntegral.Ito
public import PathLaws.Brownian.OccupationExponential.Basic

@[expose] public section

/-!
# The bounded path functional J

The functional J of [BI-3.4] is continuous in the path and ordered endpoints,
additive over adjacent intervals, and odd under reversal of the difference
orientation D = X² - X¹. Its defining time integral is integrable for every
continuous path, including zero horizons and equal endpoints.

Reference paths are parametrized by the real interval [0,T]. The map
`pathDifference` reindexes their difference onto the nonnegative-time
interval `Iic T` used for Brownian integrals.

The identification in [BI-3.4a] uses one event for every endpoint pair.
At bounded stopping endpoints, J is the L² Brownian integral with mask
a < v ∧ v ≤ b. Membership of that integrand in the closed elementary L²
domain is proved. These identities give pre-entry vanishing and suffix
cancellation in [BI-4.1].
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-! ### Literal definitions and their integrability, [BI-3.4] -/


example {T : ℝ≥0} (X1 X2 : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (v : Iic T) :
    pathDifference X1 X2 v = X2 ⟨v.1, v.1.2, v.2⟩ - X1 ⟨v.1, v.1.2, v.2⟩ := rfl

/-- Compact support makes the supremum norm of `Rε'` finite; this
justifies the literal norm in the bound in [BI-3.4]. -/
theorem covarianceDerivative_bddAbove_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) :
    BddAbove (Set.range (fun z => |deriv (φ.covariance ε) z|)) := by
  have hR := φ.covariance_properties_provider ε
  have hc : HasCompactSupport (φ.covariance ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hR.2.2.2.1
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous
    (hR.1.continuous_deriv (by simp))
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  simpa only [Real.norm_eq_abs] using hC z


example (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) :
    covarianceDerivativeSupNorm φ ε =
      sSup (Set.range (fun z => |deriv (φ.covariance ε) z|)) := rfl

/-- The integrability accompanying the definition of `J_{a,b}(D)` in
[BI-3.4], proved for its entire continuous-path and ordered-endpoint carrier. -/
theorem pathFunctionalJ_integrable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    Integrable (fun v : Iic T => deriv (φ.covariance ε) (D v))
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) := by
  have hc : Continuous (fun v : Iic T => deriv (φ.covariance ε) (D v)) :=
    ((φ.covariance_properties_provider ε).1.continuous_deriv (by simp)).comp D.continuous
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict


example (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    {T : ℝ≥0} (D : C(Iic T, ℝ)) (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    Integrable (fun v : Iic T => deriv (φ.covariance ε) (D v))
      ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)) ∧
    pathFunctionalJ φ ε D a b =
      φ.covariancePrimitive ε (D b.1) - φ.covariancePrimitive ε (D a) -
        ∫ v : Iic T in Ioc a b.1, deriv (φ.covariance ε) (D v)
          ∂PathLaws.occupationTimeMeasure T :=
  ⟨pathFunctionalJ_integrable_provider φ ε D a b, rfl⟩

/-! ### Path properties, [BI-3.4] -/

/-- The source difference map is continuous, so it transports the jointly
measurable path weights of K2 to the difference used in [BI-3.4] and [BI-4.1]. -/
theorem pathDifference_continuous_provider (T : ℝ≥0) :
    Continuous (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => pathDifference p.1 p.2) := by
  -- Reindex the difference by the continuous inclusion of time carriers.
  let e : C(Iic T, Icc (0 : ℝ) (T : ℝ)) :=
    ⟨fun v => ⟨v.1, v.1.2, v.2⟩, by fun_prop⟩
  exact (ContinuousMap.continuous_precomp e).comp (continuous_snd.sub continuous_fst)

/-- J on an empty time interval is zero; [BI-3.4]. This includes a stop
at the cap and the zero-length intervals for identical starts in [BI-4.1]. -/
theorem pathFunctionalJ_self_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ)) (a : Iic T) :
    pathFunctionalJ φ ε D a ⟨a, le_rfl⟩ = 0 := by
  -- The endpoint increments and the empty-interval integral vanish.
  simp only [pathFunctionalJ, Ioc_self, setIntegral_empty, sub_self]

/-- Additivity of the literal functional in [BI-3.4], used to split
at support entry and first meeting in [BI-4.1]. -/
theorem pathFunctionalJ_add_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a b c : Iic T) (hab : a ≤ b) (hbc : b ≤ c) :
    pathFunctionalJ φ ε D a ⟨c, hab.trans hbc⟩ =
      pathFunctionalJ φ ε D a ⟨b, hab⟩ + pathFunctionalJ φ ε D b ⟨c, hbc⟩ := by
  -- Split the ordinary time integral at the middle endpoint.
  have hint := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl b))
    measurableSet_Ioc (pathFunctionalJ_integrable_provider φ ε D a ⟨b, hab⟩)
    (pathFunctionalJ_integrable_provider φ ε D b ⟨c, hbc⟩)
  rw [Ioc_union_Ioc_eq_Ioc hab hbc] at hint
  unfold pathFunctionalJ
  rw [hint]
  ring

/-- Oddness of J under reversal of the difference orientation; [BI-3.4].
This is the antisymmetry used after the first-meeting suffix swap in [BI-4.1]. -/
theorem pathFunctionalJ_neg_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    pathFunctionalJ φ ε (-D) a b = -pathFunctionalJ φ ε D a b := by
  -- Both the primitive and the covariance derivative are odd.
  have hp := (φ.covariancePrimitive_properties_provider ε).2.2.1
  have hd := (φ.covariancePrimitive_properties_provider ε).2.2.2.2.2.1
  unfold pathFunctionalJ
  simp only [ContinuousMap.neg_apply]
  simp_rw [hp _, hd _, integral_neg]
  ring

/-- The literal J depends only on the path between its endpoints;
[BI-3.4]. Thus suffix oddness in [BI-4.1] needs no relation before the stop. -/
theorem pathFunctionalJ_congr_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D E : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v})
    (hDE : ∀ v ∈ Icc a b.1, D v = E v) :
    pathFunctionalJ φ ε D a b = pathFunctionalJ φ ε E a b := by
  -- Agreement on the closed interval gives both endpoint terms.
  have ha := hDE a ⟨le_rfl, b.2⟩
  have hb := hDE b.1 ⟨b.2, le_rfl⟩
  -- The open-closed integration interval lies inside that closed interval.
  have hint : (∫ v : Iic T in Ioc a b.1, deriv (φ.covariance ε) (D v)
      ∂PathLaws.occupationTimeMeasure T) =
      ∫ v : Iic T in Ioc a b.1, deriv (φ.covariance ε) (E v)
        ∂PathLaws.occupationTimeMeasure T :=
    setIntegral_congr_fun measurableSet_Ioc (fun v hv =>
      congrArg (deriv (φ.covariance ε)) (hDE v ⟨hv.1.le, hv.2⟩))
  simp only [pathFunctionalJ, ha, hb, hint]

/-- The bound `|J_{a,b}| ≤ 1 + T ‖Rε'‖∞` of [BI-3.4] holds for
every continuous path and every ordered endpoint pair, with no random constant. -/
theorem pathFunctionalJ_abs_le_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v}) :
    |pathFunctionalJ φ ε D a b| ≤ 1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε :=
  by
  -- The primitive contributes at most one.
  have hp := (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1
  have hends : |φ.covariancePrimitive ε (D b.1) -
      φ.covariancePrimitive ε (D a)| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [hp (D b.1), hp (D a)])
  -- The derivative is bounded by its literal supremum norm.
  have hbound (v : Iic T) : |deriv (φ.covariance ε) (D v)| ≤
      covarianceDerivativeSupNorm φ ε :=
    le_csSup (covarianceDerivative_bddAbove_provider φ ε) (mem_range_self _)
  have hnonneg : 0 ≤ covarianceDerivativeSupNorm φ ε :=
    (abs_nonneg _).trans (hbound a)
  -- Total occupation time is the horizon, including when the horizon is zero.
  have hmass : (PathLaws.occupationTimeMeasure T).real univ = (T : ℝ) := by
    have hm := congrArg (fun μ : Measure ℝ => μ univ)
      (PathLaws.OccupationExponential.map_occupationTimeMeasure T)
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ] at hm
    simpa [measureReal_def, T.2] using congrArg ENNReal.toReal hm
  have hsub : ((PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1)).real univ ≤
      (T : ℝ) := by
    rw [← hmass]
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measureReal_mono (subset_univ _)
  have hint := norm_integral_le_of_norm_le_const
    (f := fun v : Iic T => deriv (φ.covariance ε) (D v))
    (C := covarianceDerivativeSupNorm φ ε)
    (μ := (PathLaws.occupationTimeMeasure T).restrict (Ioc a b.1))
    (Filter.Eventually.of_forall (fun v => by simpa only [Real.norm_eq_abs] using hbound v))
  have hint' : |∫ v : Iic T in Ioc a b.1, deriv (φ.covariance ε) (D v)
      ∂PathLaws.occupationTimeMeasure T| ≤ (T : ℝ) * covarianceDerivativeSupNorm φ ε := by
    rw [Real.norm_eq_abs] at hint
    exact hint.trans ((mul_le_mul_of_nonneg_left hsub hnonneg).trans_eq (mul_comm _ _))
  exact (abs_sub _ _).trans (add_le_add hends hint')

private def clampTime (T : ℝ≥0) (x : ℝ) : Iic T :=
  ⟨min T (Real.toNNReal x), min_le_left _ _⟩

private lemma continuous_clampTime (T : ℝ≥0) : Continuous (clampTime T) := by
  unfold clampTime
  fun_prop

private lemma clampTime_coe {T : ℝ≥0} (u : Iic T) : clampTime T (u.1 : ℝ) = u := by
  apply Subtype.ext
  change min T (Real.toNNReal (u.1 : ℝ)) = u.1
  rw [Real.toNNReal_coe]
  exact min_eq_right u.2

private lemma occupation_integral_Ioc {T : ℝ≥0} (g : C(Iic T, ℝ))
    (a b : Iic T) (hab : a ≤ b) :
    (∫ v in Ioc a b, g v ∂PathLaws.occupationTimeMeasure T) =
      ∫ v in (a.1 : ℝ)..(b.1 : ℝ), g (clampTime T v) := by
  let e : Iic T → ℝ := fun v => v.1
  have he : Measurable e := by fun_prop
  have hg : Continuous (fun x : ℝ => g (clampTime T x)) :=
    g.continuous.comp (continuous_clampTime T)
  have hm := setIntegral_map (μ := PathLaws.occupationTimeMeasure T)
    (s := Ioc (a.1 : ℝ) (b.1 : ℝ)) measurableSet_Ioc hg.aestronglyMeasurable he.aemeasurable
  rw [PathLaws.OccupationExponential.map_occupationTimeMeasure] at hm
  have hpre : e ⁻¹' Ioc (a.1 : ℝ) (b.1 : ℝ) = Ioc a b := by ext v; rfl
  have hsub : Ioc (a.1 : ℝ) (b.1 : ℝ) ⊆ Icc 0 (T : ℝ) := by
    intro v hv
    exact ⟨a.1.2.trans hv.1.le, hv.2.trans (by exact_mod_cast b.2)⟩
  rw [hpre, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub] at hm
  simp only [e, clampTime_coe] at hm
  rw [intervalIntegral.integral_of_le (show (a.1 : ℝ) ≤ b.1 by exact_mod_cast hab)]
  exact hm.symm

/-- J is jointly continuous in the uniform path topology and its ordered
endpoints; [BI-3.4]. In particular, this includes coinciding endpoints. -/
theorem pathFunctionalJ_continuous_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Continuous (fun z : C(Iic T, ℝ) × {p : Iic T × Iic T // p.1 ≤ p.2} =>
      pathFunctionalJ φ ε z.1 z.2.1.1 ⟨z.2.1.2, z.2.2⟩) := by
  -- Extend paths constantly beyond the closed horizon to use ordinary primitives.
  let Z := C(Iic T, ℝ) × {p : Iic T × Iic T // p.1 ≤ p.2}
  let f : C(Iic T, ℝ) → ℝ → ℝ := fun D v =>
    deriv (φ.covariance ε) (D (clampTime T v))
  have hf : Continuous f.uncurry :=
    ((φ.covariance_properties_provider ε).1.continuous_deriv (by simp)).comp
      (continuous_fst.eval ((continuous_clampTime T).comp continuous_snd))
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := 0) hf
  have ha : Continuous (fun z : Z => (z.2.1.1.1 : ℝ)) := by dsimp only [Z]; fun_prop
  have hb : Continuous (fun z : Z => (z.2.1.2.1 : ℝ)) := by dsimp only [Z]; fun_prop
  have hint : Continuous (fun z : Z =>
      ∫ v : Iic T in Ioc z.2.1.1 z.2.1.2,
        deriv (φ.covariance ε) (z.1 v) ∂PathLaws.occupationTimeMeasure T) := by
    have heq (z : Z) : (∫ v : Iic T in Ioc z.2.1.1 z.2.1.2,
        deriv (φ.covariance ε) (z.1 v) ∂PathLaws.occupationTimeMeasure T) =
        (∫ v in 0..(z.2.1.2.1 : ℝ), f z.1 v) -
          ∫ v in 0..(z.2.1.1.1 : ℝ), f z.1 v := by
      have ht := occupation_integral_Ioc
        ⟨fun v => deriv (φ.covariance ε) (z.1 v),
          ((φ.covariance_properties_provider ε).1.continuous_deriv (by simp)).comp z.1.continuous⟩
        _ _ z.2.2
      change (∫ v : Iic T in Ioc z.2.1.1 z.2.1.2, deriv (φ.covariance ε) (z.1 v)
        ∂PathLaws.occupationTimeMeasure T) = ∫ v in (z.2.1.1.1 : ℝ)..(z.2.1.2.1 : ℝ), f z.1 v at ht
      rw [ht]
      have h := intervalIntegral.integral_add_adjacent_intervals
        ((hf.comp (continuous_const (y := z.1) |>.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (z.2.1.1.1 : ℝ))
        ((hf.comp (continuous_const (y := z.1) |>.prodMk continuous_id)).intervalIntegrable (μ := volume) (z.2.1.1.1 : ℝ) (z.2.1.2.1 : ℝ))
      dsimp only [Function.comp_def, Function.uncurry, id_eq] at h
      linarith only [h]
    simp_rw [heq]
    exact (hprim.comp (continuous_fst.prodMk hb)).sub
      (hprim.comp (continuous_fst.prodMk ha))
  -- Endpoint evaluation and the time integral are jointly continuous.
  have hp := (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  dsimp only [Z] at hint ⊢
  exact ((hp.comp (continuous_fst.eval (by fun_prop))).sub
    (hp.comp (continuous_fst.eval (by fun_prop)))).sub hint

/-- The joint measurability of J and its endpoints in [BI-3.4] permits
its evaluation at the support-entry and meeting times in [BI-4.1]. -/
theorem pathFunctionalJ_measurable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Measurable (fun z : C(Iic T, ℝ) × {p : Iic T × Iic T // p.1 ≤ p.2} =>
      pathFunctionalJ φ ε z.1 z.2.1.1 ⟨z.2.1.2, z.2.2⟩) := by
  exact (pathFunctionalJ_continuous_provider φ ε T).measurable

private lemma primitive_gradient (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
      φ.covariancePrimitive ε (y 0 + d)) x =
      φ.covariance ε (x 0 + d) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 := by
  have hq := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x) |>.add_const d
  exact ((φ.covariancePrimitive_properties_provider ε).2.2.2.1 (x 0 + d)
    |>.comp_hasFDerivAt x hq).fderiv

private lemma primitive_hessian (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
      φ.covariancePrimitive ε (y 0 + d))) x
      (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) =
      deriv (φ.covariance ε) (x 0 + d) := by
  have he := funext (primitive_gradient φ ε d)
  rw [he]
  have hq := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x) |>.add_const d
  have hr := ((φ.covariance_properties_provider ε).1.differentiable (by simp)
    (x 0 + d)).hasDerivAt.comp_hasFDerivAt x hq
  have hh : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
      φ.covariance ε (y 0 + d) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x =
      (deriv (φ.covariance ε) (x 0 + d) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) :=
    (hr.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)).fderiv
  rw [hh]
  simp

/-- For a difference D of variance rate two, Itô's formula identifies J
with increments of a continuous Brownian integral on one event for every
endpoint pair. The actual integrand belongs to the closed elementary L²
domain. The local construction and the square-integrable version agree
for this bounded integrand; [BI-3.4a]. -/
theorem pathFunctionalJ_brownian_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (D : Ω → C(Iic T, ℝ)) (d : ℝ)
    (hD : PathLaws.IsBrownianVectorOn ℱ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => D ω u - d)) P) :
    ∃ (f : PathLaws.elementaryIntegralDomain ℱ T P) (I : Iic T → Ω → ℝ),
      (∀ᵐ z ∂PathLaws.timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.1 z = φ.covariance ε (D z.2 ⟨z.1, hz⟩)) ∧
      PathLaws.IsContinuousBrownianIntegral hD 0 f I ∧
      PathLaws.IsLocalBrownianIntegral hD 0 (fun u ω => φ.covariance ε (D ω u)) I ∧
      (∀ u : Iic T, MemLp (I u) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ (a b : Iic T) (hab : a ≤ b),
        pathFunctionalJ φ ε (D ω) a ⟨b, hab⟩ = I b ω - I a ω := by
  classical
  have : IsProbabilityMeasure P := hD.probability
  let B := fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => D ω u - d)
  let H := fun u ω => φ.covariance ε (D ω u)
  let F : PathLaws.C12Function (Fin 1) T := PathLaws.C12Function.ofSpatial T
    (fun x => φ.covariancePrimitive ε (x 0 + d))
    (((φ.covariancePrimitive_properties_provider ε).2.1.of_le (by norm_num)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.add contDiff_const))
  -- The scalar derivative is R and the variance-two generator is R'.
  have hgrad (u : Iic T) (x : EuclideanSpace ℝ (Fin 1)) :
      F.gradient u x (EuclideanSpace.single 0 1) = φ.covariance ε (x 0 + d) := by
    change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
      φ.covariancePrimitive ε (y 0 + d)) x) _ = _
    rw [primitive_gradient]
    simp
  have hgen (u : Iic T) (x : EuclideanSpace ℝ (Fin 1)) :
      F.generator (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u x =
        deriv (φ.covariance ε) (x 0 + d) := by
    change 0 + (1 / 2 : ℝ) * (∑ i : Fin 1, ∑ j : Fin 1,
      (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j *
        (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) =>
          φ.covariancePrimitive ε (y 0 + d))) x
            (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) = _
    simp [primitive_hessian]
  have hvar0 : eVariationOn (fun _ : Iic T => (0 : EuclideanSpace ℝ (Fin 1))) univ = 0 :=
    eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  have hA : PathLaws.IsContinuousFiniteVariationProcess
      (fun (_ : Iic T) (_ : Ω) => (0 : EuclideanSpace ℝ (Fin 1))) P :=
    ⟨fun _ => measurable_const, Filter.Eventually.of_forall (fun _ => continuous_const),
      Filter.Eventually.of_forall (fun _ => by
        change eVariationOn (fun _ : Iic T => (0 : EuclideanSpace ℝ (Fin 1))) univ ≠ ∞
        rw [hvar0]
        exact ENNReal.zero_ne_top)⟩
  -- Apply the common-event local Itô formula with no finite-variation part.
  obtain ⟨I, hI, hformula⟩ := PathLaws.ito_formula_provider hD
    (fun _ _ => 0) hA (fun _ => measurable_const) F
  have hIloc : PathLaws.IsLocalBrownianIntegral hD 0 H (I 0) := by
    have hi := hI 0
    simpa only [Pi.zero_apply, add_zero, hgrad, B, WithLp.ofLp_toLp, sub_add_cancel] using hi
  have hDm (u : Iic T) : Measurable[ℱ u.1] (fun ω => D ω u) := by
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.measurable.comp
      (hD.adapted u)
    simpa only [EuclideanSpace.coe_proj, Function.comp_def, WithLp.ofLp_toLp, sub_add_cancel] using hm.add_const d
  have hHm (u : Iic T) : Measurable[ℱ u.1] (H u) :=
    (φ.covariance_properties_provider ε).1.continuous.measurable.comp (hDm u)
  have hHc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω) :=
    Filter.Eventually.of_forall (fun ω =>
      (φ.covariance_properties_provider ε).1.continuous.comp (D ω).continuous)
  have hcompact : HasCompactSupport (φ.covariance ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (φ.covariance_properties_provider ε).2.2.2.1
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous
    (φ.covariance_properties_provider ε).1.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hbound : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C :=
    Filter.Eventually.of_forall (fun ω u => by simpa only [Real.norm_eq_abs] using hC (D ω u))
  -- Boundedness upgrades the local integral to the actual closed L² domain.
  obtain ⟨f, hf, hIf, hmem⟩ := hIloc.of_integrable_sq_provider hHm hHc
    (PathLaws.integrable_sq_of_bounded_continuous_adapted H hHm hHc C hC0 hbound)
  refine ⟨f, I 0, hf, hIf, hIloc, hmem, ?_⟩
  filter_upwards [hformula] with ω hω
  obtain ⟨hv, _, _, he⟩ := hω
  have hv0 : hv.vectorMeasure = 0 := by
    apply MeasureTheory.VectorMeasure.variation_eq_zero.mp
    apply Measure.measure_univ_eq_zero.mp
    exact le_antisymm (hv.variation_vectorMeasure_univ_le.trans_eq hvar0) bot_le
  intro a b hab
  have heq := he a b hab
  simp only [add_zero, hv0, MeasureTheory.VectorMeasure.restrict_zero,
    MeasureTheory.VectorMeasure.integral_zero_vectorMeasure,
    Fin.sum_univ_one, hgen] at heq
  simp only [F, PathLaws.C12Function.ofSpatial, sub_add_cancel] at heq
  unfold pathFunctionalJ
  linarith only [heq]

/-- At bounded stopping endpoints, the same literal J is the L² Brownian
integral of `1_{a < v ≤ b} Rε(D_v)`. The stops and the integrand may observe
the full specified filtration. This is the [BI-3.4a] interval convention
needed for the pre-entry vanishing in [BI-4.1]; membership is a conclusion. -/
theorem pathFunctionalJ_stopped_brownian_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (D : Ω → C(Iic T, ℝ)) (d : ℝ)
    (hD : PathLaws.IsBrownianVectorOn ℱ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => D ω u - d)) P)
    (a b : Ω → Iic T)
    (ha : IsStoppingTime ℱ (fun ω => ((a ω).1 : WithTop ℝ≥0)))
    (hb : IsStoppingTime ℱ (fun ω => ((b ω).1 : WithTop ℝ≥0)))
    (hab : ∀ ω, a ω ≤ b ω) :
    ∃ f : PathLaws.elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂PathLaws.timeProbabilityMeasure T P,
        f.1 z = if hz : z.1 ≤ T then
          if (a z.2).1 < z.1 ∧ z.1 ≤ (b z.2).1 then
            φ.covariance ε (D z.2 ⟨z.1, hz⟩) else 0 else 0) ∧
      (fun ω => pathFunctionalJ φ ε (D ω) (a ω) ⟨b ω, hab ω⟩) =ᵐ[P]
        (PathLaws.brownianIntegralL2 hD 0 ⟨T, le_rfl⟩ f : Ω → ℝ) := by
  classical
  have : IsProbabilityMeasure P := hD.probability
  -- Use the same continuous version for every endpoint pair.
  obtain ⟨f, I, hf, hI, _, _, hJ⟩ := pathFunctionalJ_brownian_provider φ ε D d hD
  -- The stopped-interval identity constructs the masked input in the closed L² domain.
  obtain ⟨g, K, hg, hK, hKI⟩ := hI.stopped_interval_provider a b ha hb hab
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hg, hf, PathLaws.ae_timeProbabilityMeasure_mem_Ioc T P]
      with z hgz hfz hzt
    rw [hgz]
    simp only [PathLaws.stoppedIntervalIntegrand, dite_eq_left hzt.2, hfz hzt.2]
  · -- Evaluate both common-event identities at the bounded random stops.
    filter_upwards [hJ, hKI, hK.2.2 ⟨T, le_rfl⟩] with ω hJω hKIω hKω
    rw [hJω (a ω) (b ω) (hab ω)]
    have he := hKIω ⟨T, le_rfl⟩
    have htop (u : Iic T) : min (⟨T, le_rfl⟩ : Iic T) u = u :=
      min_eq_right u.2
    rw [htop, htop] at he
    exact he.symm.trans hKω

end KPZInvariance
