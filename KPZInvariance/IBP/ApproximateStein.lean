module

public import KPZInvariance.Frozen.BI.K7BApproximateStein.SteinCoefficient
public import KPZInvariance.Frozen.BI.K7BApproximateStein.IsPathFunctionalJExpectationVersion
public import KPZInvariance.Mollified.Regularity
public import KPZInvariance.Cancellation.PathFunctional
public import GaussianAnalysis.Characterization.Stein
public import KPZInvariance.IBP.ApproximateSteinAux
public import Mathlib.Analysis.Convolution

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

/-- Both integrals defining `Kε = ∫ f (Rε ⋆ f)` in [BI-3.4] are
absolute on the entire smooth compactly supported test carrier. -/
theorem steinCoefficient_integrable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (f : SpatialTestFunction) :
    (∀ x : ℝ, Integrable (fun y => φ.covariance ε y * f.1 (x - y))) ∧
    Integrable (fun x => f.1 x * (φ.covariance ε ⋆ f.1) x) := by
  have hR := (φ.covariance_properties_provider ε).1.continuous
  have hc : Continuous (φ.covariance ε ⋆ f.1) :=
    f.2.2.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hR.locallyIntegrable f.2.1.continuous
  refine ⟨?_, (f.2.1.continuous.mul hc).integrable_of_hasCompactSupport f.2.2.mul_right⟩
  intro x
  exact f.2.2.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hR.locallyIntegrable f.2.1.continuous x




/-- The bulk insertion minus the initial-slope terminal insertion leaves
`-rε(D₀)-J_{0,T}(D)` at the same scale; [BI-3.4]. This literal path identity
uses K7A's time carrier and K5's real-interval integral. K7A identifies
the same J with the reference Brownian integral. -/
theorem matched_covariance_cancellation_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    forcingCovarianceIntegral φ ε T X₁ X₂ -
        φ.covariancePrimitive ε (X₂ ⟨T, T.2, le_rfl⟩ - X₁ ⟨T, T.2, le_rfl⟩) =
      -φ.covariancePrimitive ε (X₂ ⟨0, le_rfl, T.2⟩ - X₁ ⟨0, le_rfl, T.2⟩) -
        pathFunctionalJ φ ε (pathDifference X₁ X₂) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩ := by
  -- Identify the occupation-time integral with the real-interval insertion.
  let g : ℝ → ℝ := fun v => deriv (φ.covariance ε)
    (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)
  have hg : Continuous g :=
    ((φ.covariance_properties_provider ε).1.continuous_deriv (by simp)).comp
      ((X₂.IccExtend T.2).continuous.sub (X₁.IccExtend T.2).continuous)
  have hm := setIntegral_map (μ := PathLaws.occupationTimeMeasure T)
    (s := Ioc (0 : ℝ) (T : ℝ)) measurableSet_Ioc hg.aestronglyMeasurable
    (show Measurable (fun v : Iic T => (v.1 : ℝ)) by fun_prop).aemeasurable
  rw [PathLaws.OccupationExponential.map_occupationTimeMeasure] at hm
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Icc 0 (T : ℝ) :=
    fun _ hv => ⟨hv.1.le, hv.2⟩
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub] at hm
  have heq (v : Iic T) : g (v.1 : ℝ) =
      deriv (φ.covariance ε) (pathDifference X₁ X₂ v) := by
    have h₂ : (X₂.IccExtend T.2) (v.1 : ℝ) = X₂ ⟨v.1, v.1.2, v.2⟩ :=
      Set.IccExtend_of_mem T.2 X₂ ⟨v.1.2, v.2⟩
    have h₁ : (X₁.IccExtend T.2) (v.1 : ℝ) = X₁ ⟨v.1, v.1.2, v.2⟩ :=
      Set.IccExtend_of_mem T.2 X₁ ⟨v.1.2, v.2⟩
    exact congrArg (deriv (φ.covariance ε)) (congrArg₂ (· - ·) h₂ h₁)
  simp_rw [heq] at hm
  have hm2 := (intervalIntegral.integral_of_le (f := g) (μ := (volume : Measure ℝ)) T.2).trans hm
  -- Subtracting the terminal primitive leaves the negative initial primitive and J.
  have hi : forcingCovarianceIntegral φ ε T X₁ X₂ =
      ∫ v : Iic T in Ioc (⟨0, T.2⟩ : Iic T) ⟨T, le_rfl⟩,
        deriv (φ.covariance ε) (pathDifference X₁ X₂ v)
          ∂PathLaws.occupationTimeMeasure T := hm2
  rw [hi]
  unfold pathFunctionalJ
  simp only [pathDifference, ContinuousMap.coe_mk, NNReal.coe_zero]
  ring



/-- Spatial integration by parts turns the initial endpoint term into
`Kε`; [BI-3.4]. The one-variable and two-variable formulas retain their
absolute integrability and the orientation `x₂-x₁`. -/
theorem steinCoefficient_endpoint_identity_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (f : SpatialTestFunction) :
    (∀ x₁ : ℝ,
      Integrable (fun x₂ => deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) ∧
      Integrable (fun x₂ => f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      -(∫ x₂, deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) =
        (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) = (φ.covariance ε ⋆ f.1) x₁) ∧
    Integrable (fun x : ℝ × ℝ =>
      f.1 x.1 * deriv f.1 x.2 * φ.covariancePrimitive ε (x.2 - x.1))
      ((volume : Measure ℝ).prod volume) ∧
    -(∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
      φ.covariancePrimitive ε (x.2 - x.1) ∂(volume : Measure ℝ).prod volume) =
        steinCoefficient φ ε f := by
  have hR := φ.covariance_properties_provider ε
  have hr := φ.covariancePrimitive_properties_provider ε
  have hsingle (x₁ : ℝ) :
      Integrable (fun x₂ => deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) ∧
      Integrable (fun x₂ => f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      -(∫ x₂, deriv f.1 x₂ * φ.covariancePrimitive ε (x₂ - x₁)) =
        (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) ∧
      (∫ x₂, f.1 x₂ * φ.covariance ε (x₂ - x₁)) = (φ.covariance ε ⋆ f.1) x₁ := by
    -- Compact support supplies the three integrable products for spatial IBP.
    have hc : Continuous (fun x => φ.covariancePrimitive ε (x - x₁)) :=
      hr.2.1.continuous.comp (continuous_id.sub continuous_const)
    have hi : Integrable (fun x => deriv f.1 x * φ.covariancePrimitive ε (x - x₁)) := ((f.2.1.continuous_deriv (by simp)).mul hc).integrable_of_hasCompactSupport
      f.2.2.deriv.mul_right
    have hj : Integrable (fun x => f.1 x * φ.covariance ε (x - x₁)) := (f.2.1.continuous.mul
      (hR.1.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      f.2.2.mul_right
    have hk : Integrable (fun x => f.1 x * φ.covariancePrimitive ε (x - x₁)) := (f.2.1.continuous.mul hc).integrable_of_hasCompactSupport f.2.2.mul_right
    have hd (x : ℝ) : HasDerivAt (fun y => φ.covariancePrimitive ε (y - x₁))
        (φ.covariance ε (x - x₁)) x := by
      simpa only [mul_one, Function.comp_def, id_eq] using (hr.2.2.2.1 (x - x₁)).comp x ((hasDerivAt_id x).sub_const x₁)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (f.2.1.differentiable (by simp) x).hasDerivAt)
      (fun x _ => hd x) hj hi hk
    refine ⟨hi, hj, hibp.symm, ?_⟩
    -- Evenness puts the kernel in the convolution orientation.
    rw [convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards [] with x₂
    change f.1 x₂ * φ.covariance ε (x₂ - x₁) = φ.covariance ε (x₁ - x₂) * f.1 x₂
    rw [← neg_sub x₁ x₂, hR.2.1 (x₁ - x₂), mul_comm]
  have hprod : Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2)
      ((volume : Measure ℝ).prod volume) :=
    (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2).mul_prod
      ((f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv)
  -- The bounded primitive makes the two-variable integral absolute.
  have hi : Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
      φ.covariancePrimitive ε (x.2 - x.1)) ((volume : Measure ℝ).prod volume) :=
    hprod.mul_bdd (hr.2.1.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hr.2.2.2.2.1 (x.2 - x.1))
  refine ⟨hsingle, hi, ?_⟩
  -- Fubini and the one-variable IBP identify the outer coefficient.
  rw [integral_prod _ hi]
  simp_rw [mul_assoc, integral_const_mul]
  rw [← integral_neg]
  unfold steinCoefficient
  apply integral_congr_ae
  filter_upwards [] with x
  rw [neg_mul_eq_mul_neg, (hsingle x).2.2.1, (hsingle x).2.2.2]

/-- The bounded J insertion has a jointly measurable polymer expectation version; [BI-3.4]. -/
theorem exists_pathFunctionalJ_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) :
    ∃ E : (ℝ × ℝ) × Ω → ℝ,
      IsPathFunctionalJExpectationVersion S b φ ε s T ν E ∧
      ∀ x₁ x₂ ω, |E ((x₁, x₂), ω)| ≤
        1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε := by
  let I := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    pathFunctionalJ φ ε (pathDifference q.1 q.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
  let e : {p : Iic T × Iic T // p.1 ≤ p.2} :=
    ⟨(⟨0, T.2⟩, ⟨T, le_rfl⟩), T.2⟩
  have hI : Continuous I := (pathFunctionalJ_continuous_provider φ ε T).comp
    ((pathDifference_continuous_provider T).prodMk (continuous_const (y := e)))
  let C := 1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε
  have hb (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : |I (X₁, X₂)| ≤ C :=
    pathFunctionalJ_abs_le_provider φ ε _ _ _
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  obtain ⟨E, hE, bE, _⟩ :=
    exists_bounded_polymer_pair_mean P S b φ ε s T ν Z mZ I hI C hC hb hZ
  exact ⟨E, hE, bE⟩

/-- Matched cancellation survives the guarded product-polymer average; [BI-3.4]. -/
theorem matched_covariance_expectation {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (B C E : (ℝ × ℝ) × Ω → ℝ)
    (hB : IsForcingCovarianceInsertionVersion S b φ ε s T ν B)
    (hC : IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C)
    (hE : IsPathFunctionalJExpectationVersion S b φ ε s T ν E)
    (x₁ x₂ : ℝ) : ∀ᵐ ω ∂P,
      B ((x₁, x₂), ω) - C ((x₁, x₂), ω) =
        -φ.covariancePrimitive ε (x₂ - x₁) - E ((x₁, x₂), ω) := by
  filter_upwards [hB.2 x₁ x₂, hC.2 x₁ x₂, hE.2 x₁ x₂] with ω hb hc he
  obtain ⟨hiB, eqB⟩ := hb.2.2 hb.1 hb.2.1
  obtain ⟨hiC, eqC⟩ := hc.2.2 hb.1 hb.2.1
  obtain ⟨hiE, eqE⟩ := he.2.2 hb.1 hb.2.1
  let μ₁ := polymerLaw S b φ ε s T ν x₁ ⟨ω, hb.1⟩
  let μ₂ := polymerLaw S b φ ε s T ν x₂ ⟨ω, hb.2.1⟩
  have : IsProbabilityMeasure μ₁ := (polymerLaw_probability_provider P S b φ ε s T ν x₁ ⟨ω, hb.1⟩).2.2
  have : IsProbabilityMeasure μ₂ := (polymerLaw_probability_provider P S b φ ε s T ν x₂ ⟨ω, hb.2.1⟩).2.2
  -- Absolute continuity preserves the deterministic initial points.
  have hstart (x : ℝ) (h : ω ∈ polymerDomain S b φ ε s T ν x) :
      ∀ᵐ X ∂polymerLaw S b φ ε s T ν x ⟨ω, h⟩, X ⟨0, le_rfl, T.2⟩ = x :=
    polymerLaw_start_ae S b φ ε s T ν x ⟨ω, h⟩
  have hs : ∀ᵐ q ∂μ₁.prod μ₂,
      q.1 ⟨0, le_rfl, T.2⟩ = x₁ ∧ q.2 ⟨0, le_rfl, T.2⟩ = x₂ := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards [hstart x₁ hb.1] with X₁ h₁
    exact (hstart x₂ hb.2.1).mono fun X₂ h₂ => ⟨h₁, h₂⟩
  have hpath : (fun q => forcingCovarianceIntegral φ ε T q.1 q.2 -
      φ.covariancePrimitive ε (q.2 ⟨T, T.2, le_rfl⟩ - q.1 ⟨T, T.2, le_rfl⟩)) =ᵐ[μ₁.prod μ₂]
      (fun q => -φ.covariancePrimitive ε (x₂ - x₁) -
        pathFunctionalJ φ ε (pathDifference q.1 q.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩) := by
    filter_upwards [hs] with q hq
    simpa only [hq.1, hq.2] using matched_covariance_cancellation_provider φ ε T q.1 q.2
  -- Integrate the literal path identity, keeping each integral absolute.
  change C ((x₁, x₂), ω) = ∫ q, φ.covariancePrimitive ε
    (q.2 ⟨T, T.2, le_rfl⟩ - q.1 ⟨T, T.2, le_rfl⟩) ∂μ₁.prod μ₂ at eqC
  rw [eqB, eqC, eqE, ← integral_sub hiB hiC, integral_congr_ae hpath,
    integral_sub (integrable_const _) hiE, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- The repaired finite-scale Stein identity of [BI-3.4]. K5's forcing
identity and K6's initial-slope identity cancel their matched terminal
terms, leaving the negative J error and the coefficient Kε. All versions
are produced before the tests; every path, space and environment integral
is absolute. K16A uses this identity with K13's vanishing J error and
K15B's logarithmic-pairing convergence. -/
theorem exists_approximate_stein_identity_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ (Z : Ω → PositiveProfile) (E : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsPathFunctionalJExpectationVersion S b φ ε s T ν E ∧
      (∀ x₁ x₂ ω, |E ((x₁, x₂), ω)| ≤
        1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε) ∧
      ∀ f : SpatialTestFunction,
        (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Z ω).1 x))) ∧
        Integrable (fun ω => slopePairing f (Z ω)) P ∧
        ∀ (F : ℝ → ℝ), GaussianAnalysis.is_bounded_c1 F →
          Integrable (fun ω => slopePairing f (Z ω) * F (slopePairing f (Z ω))) P ∧
          Integrable (fun ω => deriv F (slopePairing f (Z ω))) P ∧
          (∀ x : ℝ × ℝ, Integrable (fun ω =>
            deriv F (slopePairing f (Z ω)) * E (x, ω)) P) ∧
          Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
            (deriv F (slopePairing f (Z q.2)) * E q))
            (((volume : Measure ℝ).prod volume).prod P) ∧
          Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
            (∫ ω, deriv F (slopePairing f (Z ω)) * E (x, ω) ∂P))
            ((volume : Measure ℝ).prod volume) ∧
          (∫ ω, slopePairing f (Z ω) * F (slopePairing f (Z ω)) ∂P) =
            steinCoefficient φ ε f * (∫ ω, deriv F (slopePairing f (Z ω)) ∂P) -
              ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
                (∫ ω, deriv F (slopePairing f (Z ω)) * E (x, ω) ∂P)
                ∂(volume : Measure ℝ).prod volume := by
  -- Choose common versions before the tests, using the initial-data identity.
  obtain ⟨Z, U, C, hZ, hU, hC, _, hinit⟩ :=
    exists_initialSlope_identity_provider P S b φ ε hε s T hT ν
  obtain ⟨E, hE, bE⟩ := exists_pathFunctionalJ_version P S b φ ε s T ν Z hZ.1 hZ.2.2
  obtain ⟨A₀, hA₀⟩ := exists_forcing_insertion_version P S b φ ε hε s T hT ν Z hZ.1 hZ.2.2
  refine ⟨Z, E, hZ, hE, bE, fun f => ?_⟩
  have hiY := (slopePairing_insertion_decomposition P S b φ ε hε s T hT ν Z hZ A₀ U hA₀ hU f).1
  refine ⟨fun ω => slopePairing_integrable_provider f (Z ω), hiY, fun F hF => ?_⟩
  obtain ⟨N, hN⟩ := hF.2
  have mF := hF.1.continuous.measurable.comp (measurable_slopePairing_version f Z hZ.1)
  have hiYF := hiY.mul_bdd mF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => (hN _).1)
  obtain ⟨hiH, hiE, _, hiOE⟩ := pathFunctionalJ_error_integrable P Z hZ.1 E hE.1
    (1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε) (fun x ω => bE x.1 x.2 ω) f F hF
  have herr := pathFunctionalJ_error_integrable P Z hZ.1 E hE.1
    (1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε) (fun x ω => bE x.1 x.2 ω) f F hF
  refine ⟨hiYF, hiH, hiE, herr.2.2.1, hiOE, ?_⟩
  -- Transfer the forcing identity to the same continuous partition version.
  obtain ⟨Z', A, B, hZ', hA, hB, _, _, hiFA', hiB', _, hiOB', _, eforcing⟩ :=
    forcing_ibp_provider P S b φ ε hε s T hT ν f F hF
  have hZZ : Z' =ᵐ[P] Z := positive_profile_versions_ae_eq P Z' Z hZ'.1 hZ.1 (fun x => by
    filter_upwards [hZ'.2.2 x, hZ.2.2 x] with ω h₁ h₂
    exact h₁.2.trans h₂.2.symm)
  have heB (x : ℝ × ℝ) :
      (∫ ω, deriv F (slopePairing f (Z' ω)) * B (x, ω) ∂P) =
        ∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P :=
    integral_congr_ae (hZZ.mono fun ω h => by simp only [h])
  have hiFA : Integrable (fun ω => F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω))) P :=
    hiFA'.congr (hZZ.mono fun ω h => by simp only [h])
  have hiB (x : ℝ × ℝ) : Integrable (fun ω => deriv F (slopePairing f (Z ω)) * B (x, ω)) P :=
    (hiB' x).congr (hZZ.mono fun ω h => by simp only [h])
  have hiOB : Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
      (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P)) :=
    hiOB'.congr (Filter.Eventually.of_forall fun x => congrArg (f.1 x.1 * deriv f.1 x.2 * ·) (heB x))
  have eforcingZ : (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω)) ∂P) =
      ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
        (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P) := by
    calc
      _ = ∫ ω, F (slopePairing f (Z' ω)) * (∫ x, f.1 x * A (x, ω)) ∂P :=
        integral_congr_ae (hZZ.mono fun ω h => by simp only [h])
      _ = _ := eforcing
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (f.1 x.1 * deriv f.1 x.2 * ·) (heB x))
  obtain ⟨_, _, _, hinitF⟩ := hinit f
  obtain ⟨hiFU, hiC, _, hiOC, einitial⟩ := hinitF F hF
  have hsplit := (slopePairing_insertion_decomposition P S b φ ε hε s T hT ν Z hZ A U hA hU f).2
  -- Add the Gaussian identities, then use their matched polymer difference.
  calc
    _ = (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω)) ∂P) +
        ∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * U (x, ω)) ∂P := by
      rw [← integral_add hiFA hiFU]
      apply integral_congr_ae
      filter_upwards [hsplit] with ω hω
      rw [hω]
      ring
    _ = (∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
        (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P)) -
        ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
          (∫ ω, deriv F (slopePairing f (Z ω)) * C (x, ω) ∂P) := by
      simpa only [Measure.volume_eq_prod, sub_eq_add_neg] using congrArg₂ (· + ·) eforcingZ einitial
    _ = _ := by
      have halg := matched_insertion_integral_algebra ((volume : Measure ℝ).prod volume) P
        (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2)
        (fun x : ℝ × ℝ => φ.covariancePrimitive ε (x.2 - x.1))
        (fun ω => deriv F (slopePairing f (Z ω))) B C E hiH
        (steinCoefficient_endpoint_identity_provider φ ε f).2.1 hiB
        (fun x => hiC x.1 x.2) hiE hiOB hiOC hiOE
        (fun x => matched_covariance_expectation P S b φ ε s T ν B C E hB hC hE x.1 x.2)
      rw [(steinCoefficient_endpoint_identity_provider φ ε f).2.2] at halg
      simpa only [Measure.volume_eq_prod] using halg


end KPZInvariance
