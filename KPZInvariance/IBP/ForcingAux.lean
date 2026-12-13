module

public import KPZInvariance.Frozen.BI.K5Forcing.ForcingCovarianceIntegral
public import KPZInvariance.Frozen.BI.K5Forcing.IsPolymerShiftInsertionVersion
public import KPZInvariance.Frozen.BI.K5Forcing.IsForcingInsertionVersion
public import KPZInvariance.Frozen.BI.K5Forcing.IsForcingCovarianceInsertionVersion
public import KPZInvariance.IBP.ForcingVersion
public import KPZInvariance.Mollified.BoundedPairAverages
public import GaussianAnalysis.Characterization.Stein
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-! ### Literal covariance insertion, [BI-3.2] -/

/-- Absolute time integrability of `Rε'(X₂-X₁)` for every continuous pair;
[BI-3.2]. This accompanies the following literal definition. -/
theorem forcingCovarianceIntegral_integrable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) volume 0 T := by
  exact (((φ.covariance_properties_provider ε).1.continuous_deriv (by simp)).comp
    ((X₂.IccExtend T.2).continuous.sub
      (X₁.IccExtend T.2).continuous)).intervalIntegrable 0 T


/-! ### Literal version conditions, [BI-3.2] -/





/-- The forcing shift coefficient is the negative covariance insertion;
[BI-3.2]. This preserves the sign used in the two cancellations and in
the derivative of `F(Yε)`. -/
theorem forcing_shift_coefficient_eq_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁) X₂ =
        -forcingCovarianceIntegral φ ε T X₁ X₂ := by
  -- Reuse K4's literal forcing contraction with the approved orientation.
  exact (polymer_insertion_direction_contractions_provider φ ε s T X₁ X₂).2.1

/-- Evenness gives `Rε'(0)=0`, so differentiating the numerator against
its own frozen-path direction contributes zero; [BI-3.2]. -/
theorem forcing_self_contraction_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    deriv (φ.covariance ε) 0 = 0 ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X) X = 0 := by
  -- Evenness of the covariance makes its derivative vanish at zero.
  have hzero := (φ.covariancePrimitive_properties_provider ε).2.2.2.2.2.2
  refine ⟨hzero, ?_⟩
  rw [forcing_shift_coefficient_eq_provider]
  simp only [forcingCovarianceIntegral, sub_self, hzero, intervalIntegral.integral_zero,
    neg_zero]

/-- A deterministic fixed-scale bound and antisymmetry of the time
insertion in [BI-3.2]. The bound is chosen before the two paths. -/
theorem forcing_covariance_integral_properties_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) :
    Continuous (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => forcingCovarianceIntegral φ ε T q.1 q.2) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |deriv (φ.covariance ε) z| ≤ M) ∧
      ∀ X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ),
        |forcingCovarianceIntegral φ ε T X₁ X₂| ≤ (T : ℝ) * M ∧
        forcingCovarianceIntegral φ ε T X₂ X₁ =
          -forcingCovarianceIntegral φ ε T X₁ X₂ := by
  -- The insertion is a continuous inner product by the kernel contraction.
  have hk : Continuous (polymerLogKernel φ ε 0 T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((pathKernel_continuity_provider φ ε 0 T).2.2.1.prodMk
        (((φ.intervalTest_properties_provider ε).1.continuous).comp
          (continuous_eval_const _)))
  have hg := (polymer_insertion_direction_bounds_provider φ ε 0 T .forcing).1
  have hc : Continuous (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      polymerShiftCoefficient φ ε 0 T
        (polymerInsertionDirection φ ε 0 T .forcing q.1) q.2) :=
    (hk.comp continuous_snd).inner (hg.comp continuous_fst)
  have heq : (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => forcingCovarianceIntegral φ ε T q.1 q.2) =
      fun q => -polymerShiftCoefficient φ ε 0 T
        (polymerInsertionDirection φ ε 0 T .forcing q.1) q.2 := by
    funext q
    rw [forcing_shift_coefficient_eq_provider, neg_neg]
  refine ⟨heq ▸ hc.neg, ?_⟩
  -- Compact support supplies a bound chosen independently of both paths.
  have hp := φ.covariance_properties_provider ε
  have hs : HasCompactSupport (φ.covariance ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hp.2.2.2.1
  obtain ⟨M, hM⟩ := hs.deriv.exists_bound_of_continuous
    (hp.1.continuous_deriv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg (deriv (φ.covariance ε) 0)).trans (hM 0)
  refine ⟨M, hM0, (fun z => by simpa only [Real.norm_eq_abs] using hM z), ?_⟩
  intro X₁ X₂
  constructor
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (T : ℝ))
      (fun v _ => hM (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v))
    simpa only [forcingCovarianceIntegral, Real.norm_eq_abs, sub_zero,
      NNReal.abs_eq, mul_comm] using hb
  · -- Exchanging the paths reverses the difference and hence the odd derivative.
    have ho := (φ.covariancePrimitive_properties_provider ε).2.2.2.2.2.1
    unfold forcingCovarianceIntegral
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v _
    change deriv (φ.covariance ε) (_ - _) = -deriv (φ.covariance ε) (_ - _)
    rw [← neg_sub, ho]

/-- Exchange of two same-start polymers cancels the normalization
derivative; [BI-3.2]. This is pathwise on the positive finite domain and
does not require averaging the environment first. -/
theorem forcing_exchange_cancellation_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) :
    let μ := polymerLaw S b φ ε s T ν x ω
    let c := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ) => polymerShiftCoefficient φ ε s T
        (polymerInsertionDirection φ ε s T .forcing q.1) q.2
    Integrable c (μ.prod μ) ∧ (∫ q, c q ∂μ.prod μ) = 0 := by
  intro μ c
  have hprob : IsProbabilityMeasure μ :=
    (polymerLaw_probability_provider P S b φ ε s T ν x ω).2.2
  obtain ⟨hcont, M, _, _, hprop⟩ := forcing_covariance_integral_properties_provider φ ε T
  have heq (q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      c q = -forcingCovarianceIntegral φ ε T q.1 q.2 :=
    forcing_shift_coefficient_eq_provider φ ε s T q.1 q.2
  -- The deterministic bound makes the two-path insertion integrable.
  have hc : Continuous c := by
    have hf : c = fun q => -forcingCovarianceIntegral φ ε T q.1 q.2 := funext heq
    rw [hf]
    exact hcont.neg
  have hi : Integrable c (μ.prod μ) := Integrable.of_bound hc.measurable.aestronglyMeasurable
    ((T : ℝ) * M) (Filter.Eventually.of_forall fun q => by
      simpa only [heq, Real.norm_eq_abs, abs_neg] using (hprop q.1 q.2).1)
  refine ⟨hi, ?_⟩
  -- The product law is unchanged by swapping the two same-start paths.
  have hswap : (∫ q, c q ∂μ.prod μ) = -(∫ q, c q ∂μ.prod μ) := by
    calc
      (∫ q, c q ∂μ.prod μ) = ∫ q, c q.swap ∂μ.prod μ :=
        (integral_prod_swap c).symm
      _ = ∫ q, -c q ∂μ.prod μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun q => by
          change c q.swap = -c q
          rw [heq, heq]
          change -forcingCovarianceIntegral φ ε T q.2 q.1 =
            - -forcingCovarianceIntegral φ ε T q.1 q.2
          rw [(hprop q.1 q.2).2]
      _ = -(∫ q, c q ∂μ.prod μ) := integral_neg _
  linarith only [hswap]


/-- The signed forcing insertion admits a jointly measurable version;
normalization of the path weight gives its guarded formula in [BI-3.2]. -/
theorem exists_forcing_insertion_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) :
    ∃ A : ℝ × Ω → ℝ, IsForcingInsertionVersion S b φ ε s T ν A := by
  have hw := pathWeight_joint_provider P S b φ ε s T
  let W := fun X ω => GaussianAnalysis.basisSeriesRepresentative b S.W
    (pathKernelDerivative φ ε s T X) ω
  let A := fun q : ℝ × Ω =>
    (∫ X, pathWeight S b φ ε s T X q.2 * W X q.2 ∂referencePathLaw ν T q.1) /
      (Z q.2).1 q.1
  have mn := integral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T q.1 q.2 * W q.1 q.2) (hw.2.2.2.1.mul hw.2.1)
  have mz : Measurable (fun q : ℝ × Ω => (Z q.2).1 q.1) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst)
  obtain ⟨Z', _, _, hz'⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  refine ⟨A, mn.div mz, ?_⟩
  intro x
  filter_upwards [hZ x, hz' x] with ω hz hω
  refine ⟨hz.1, fun h => ?_⟩
  have hi := (hω.2 h).2.2.1
  refine ⟨hi, ?_⟩
  have he := (integral_withDensity_normalized (referencePathLaw ν T x)
    (fun X => pathWeight S b φ ε s T X ω) (fun X => W X ω)
    (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
    (fun X => (hw.2.2.2.2 X ω).2.1.le) _ h.1 h.2 hi).2
  change _ / (Z ω).1 x = _
  rw [hz.2]
  exact he.symm

/-- The bounded two-path covariance insertion has a jointly measurable
version, obtained by two normalized path averages; [BI-3.2]. -/
theorem exists_forcing_covariance_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) :
    ∃ B : (ℝ × ℝ) × Ω → ℝ,
      IsForcingCovarianceInsertionVersion S b φ ε s T ν B ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ x ω, |B (x, ω)| ≤ C) ∧
      ∃ U : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ,
        Measurable U ∧ (∀ X x ω, |U (X, x, ω)| ≤ C) ∧
        (∀ X₁ x₂, ∀ᵐ ω ∂P,
          Integrable (fun X₂ => forcingCovarianceIntegral φ ε T X₁ X₂ *
            pathWeight S b φ ε s T X₂ ω) (referencePathLaw ν T x₂) ∧
          U (X₁, x₂, ω) = (∫ X₂, forcingCovarianceIntegral φ ε T X₁ X₂ *
            pathWeight S b φ ε s T X₂ ω ∂referencePathLaw ν T x₂) / (Z ω).1 x₂) ∧
        ∀ x₁ x₂, ∀ᵐ ω ∂P, ∀ h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁,
          Integrable (fun X₁ => U (X₁, x₂, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) ∧
          B ((x₁, x₂), ω) = ∫ X₁, U (X₁, x₂, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩ := by
  obtain ⟨hI, M, hM, _, hb⟩ := forcing_covariance_integral_properties_provider φ ε T
  let C := (T : ℝ) * M
  have hC : 0 ≤ C := mul_nonneg T.2 hM
  obtain ⟨B, hB, bB, U, mU, bU, hU, hOuter⟩ :=
    exists_bounded_polymer_pair_mean P S b φ ε s T ν Z mZ
      (fun q => forcingCovarianceIntegral φ ε T q.1 q.2) hI C hC
      (fun X₁ X₂ => (hb X₁ X₂).1) hZ
  exact ⟨B, hB, C, hC, (fun x ω => bB x.1 x.2 ω), U, mU, bU, hU, hOuter⟩

/-- K3's absolute insertion moments dominate the signed forcing version
under joint spatial and environment integration; [BI-3.2]. -/
theorem forcing_insertion_spatial_integrable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (A : ℝ × Ω → ℝ)
    (hA : IsForcingInsertionVersion S b φ ε s T ν A) :
    Integrable (fun q : ℝ × Ω => f.1 q.1 * A q) ((volume : Measure ℝ).prod P) := by
  obtain ⟨R, _, mR, _, bR, hR, hMom⟩ :=
    mollified_insertions_spatial_moments_provider P S b φ ε hε s T hT ν
  have hdom (x) : ∀ᵐ ω ∂P, |A (x, ω)| ≤ R x ω := by
    filter_upwards [hA.2 x, hR x] with ω ha hr
    have hi := (ha.2 ha.1).1
    have hv := congrArg ENNReal.toReal ((hr.2 ha.1).1)
    have hnorm := ofReal_integral_eq_lintegral_ofReal hi.abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    change ENNReal.toReal (ENNReal.ofReal (R x ω)) =
      ENNReal.toReal (∫⁻ X, ENNReal.ofReal |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω| ∂polymerLaw S b φ ε s T ν x ⟨ω, ha.1⟩) at hv
    rw [ENNReal.toReal_ofReal (bR x ω).1, ← hnorm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at hv
    rw [(ha.2 ha.1).2, hv]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun X => GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T X) ω)
  let H := fun q : ℝ × Ω => |f.1 q.1| * R q.1 q.2
  have mH : Measurable H := (f.2.1.continuous.abs.measurable.comp measurable_fst).mul mR
  have hHpos (q) : 0 ≤ H q := mul_nonneg (abs_nonneg _) (bR q.1 q.2).1
  have hMom₁ := hMom f 1 le_rfl
  have hiEnv : Integrable (fun ω => ∫ x, |f.1 x| * R x ω) P := by
    apply memLp_one_iff_integrable.mp
    simpa only [ENNReal.ofReal_one] using hMom₁.2.1
  have hiH : Integrable H ((volume : Measure ℝ).prod P) :=
    (integrable_prod_iff' mH.aestronglyMeasurable).mpr ⟨hMom₁.1.mono fun _ h => h.1,
      hiEnv.congr (Filter.Eventually.of_forall fun ω => by
        change (∫ x, H (x, ω)) = ∫ x, ‖H (x, ω)‖
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (Real.norm_of_nonneg (hHpos (x, ω))).symm)⟩
  have mFA : Measurable (fun q : ℝ × Ω => f.1 q.1 * A q) :=
    (f.2.1.continuous.measurable.comp measurable_fst).mul hA.1
  apply hiH.mono' mFA.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le mFA.norm mH)).mpr
  filter_upwards with x
  filter_upwards [hdom x] with ω hω
  change ‖f.1 x * A (x, ω)‖ ≤ |f.1 x| * R x ω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)


/-- A bounded insertion allows exchanging its path and spatial averages;
the absolute-integrability step of [BI-3.2]. -/
theorem integral_weighted_bounded_kernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (L : A → ℝ) (r : B → ℝ) (hL : Integrable L μ) (hr : Integrable r ν)
    (U : A × B → ℝ) (mU : Measurable U) (C : ℝ) (bU : ∀ q, |U q| ≤ C) :
    (∫ a, L a * (∫ b, r b * U (a, b) ∂ν) ∂μ) =
      ∫ b, r b * (∫ a, L a * U (a, b) ∂μ) ∂ν := by
  have hi : Integrable (fun q : A × B => L q.1 * (r q.2 * U q)) (μ.prod ν) := by
    apply ((hL.abs.mul_prod hr.abs).mul_const C).mono'
      (hL.aestronglyMeasurable.comp_fst.mul
        (hr.aestronglyMeasurable.comp_snd.mul mU.aestronglyMeasurable))
    exact Filter.Eventually.of_forall fun q => by
      change ‖L q.1 * (r q.2 * U q)‖ ≤ |L q.1| * |r q.2| * C
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bU q) (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by ring)
  calc
    _ = ∫ a, ∫ b, L a * (r b * U (a, b)) ∂ν ∂μ := by simp only [integral_const_mul]
    _ = ∫ b, ∫ a, L a * (r b * U (a, b)) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by
      congr 1
      funext b
      rw [← integral_const_mul]
      congr 1
      funext a
      ring

end KPZInvariance
