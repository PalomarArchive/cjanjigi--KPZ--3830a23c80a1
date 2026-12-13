module

public import KPZInvariance.Invariance.PinnedHeightAux
public import GaussianAnalysis.Mollifier.Approximation
public import KPZInvariance.Invariance.Slope
public import KPZInvariance.Frozen.BI.K16bPinnedHeight.MollifiedIntervalSpatialTest
public import KPZInvariance.Frozen.BI.K16bPinnedHeight.PinnedHeight
public import KPZInvariance.Frozen.BI.K16bPinnedHeight.PinnedProfile

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance







/-- The derivative of the oriented interval convolution, including negative
endpoints; the interval-test identity in [BI-7.1]. -/
theorem mollifiedIntervalSpatialTest_deriv_provider
    (φ : GaussianAnalysis.RealMollifier) (δ : {d : ℝ // 0 < d})
    (a x : ℝ) :
    deriv (mollifiedIntervalSpatialTest φ δ a).1 x =
      φ.rescale δ x - φ.rescale δ (x - a) :=
  ((φ.intervalFunction_properties_provider δ a).2.2.2 x).deriv

/-- The interval pairing is the difference of two absolutely integrable
smoothed log heights; [BI-7.1]. -/
theorem slopePairing_mollifiedIntervalSpatialTest_provider
    (φ : GaussianAnalysis.RealMollifier) (δ : {d : ℝ // 0 < d})
    (a : ℝ) (u : PositiveProfile) :
    (∀ b : ℝ, Integrable (fun v => φ.rescale δ v * Real.log (u.1 (b - v)))) ∧
    Integrable (fun x => deriv (mollifiedIntervalSpatialTest φ δ a).1 x *
      Real.log (u.1 x)) ∧
    slopePairing (mollifiedIntervalSpatialTest φ δ a) u =
      (∫ v, φ.rescale δ v * Real.log (u.1 (a - v))) -
      (∫ v, φ.rescale δ v * Real.log (u.1 (-v))) := by
  have hH : Continuous (fun x => Real.log (u.1 x)) :=
    u.1.continuous.log (fun x => (u.2 x).ne')
  have hi := mollifier_continuous_integrable φ δ hH
  have hj (b : ℝ) : Integrable (fun x => φ.rescale δ (x - b) * Real.log (u.1 x)) :=
    (((φ.rescale_continuous δ).comp (continuous_id.sub continuous_const)).mul hH).integrable_of_hasCompactSupport
        ((φ.rescale_compactSupport δ).comp_homeomorph (Homeomorph.subRight b)).mul_right
  -- Evenness and the measure-preserving substitution x = b-v give convolution.
  have he (b : ℝ) : (∫ x, φ.rescale δ (x - b) * Real.log (u.1 x)) =
      ∫ v, φ.rescale δ v * Real.log (u.1 (b - v)) := by
    rw [← integral_sub_left_eq_self (fun x => φ.rescale δ (x - b) *
      Real.log (u.1 x)) volume b]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by
      dsimp only
      rw [show b - v - b = -v by ring, (φ.rescale_properties_provider δ).2.1]
  refine ⟨hi, slopePairing_integrable_provider _ u, ?_⟩
  -- Insert the interval-test derivative and split its two integrable terms.
  unfold slopePairing
  simp_rw [mollifiedIntervalSpatialTest_deriv_provider, sub_mul]
  have hj0 : Integrable (fun x => φ.rescale δ x * Real.log (u.1 x)) := by
    simpa only [sub_zero] using hj 0
  rw [integral_sub hj0 (hj a)]
  have he0 := he 0
  simp only [sub_zero, zero_sub] at he0
  rw [he0, he a, neg_sub]

/-- Interval-test pairings converge pathwise to the pinned height; [BI-7.1]. -/
theorem slopePairing_mollifiedIntervalSpatialTest_tendsto_provider
    (φ : GaussianAnalysis.RealMollifier) (u : PositiveProfile) (a : ℝ) :
    Tendsto (fun δ : {d : ℝ // 0 < d} =>
      slopePairing (mollifiedIntervalSpatialTest φ δ a) u)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (pinnedHeight u a)) := by
  have hH := u.1.continuous.log (fun x => (u.2 x).ne')
  have ht := (mollifier_continuous_tendsto φ hH a).2.sub
    (mollifier_continuous_tendsto φ hH 0).2
  simpa only [(slopePairing_mollifiedIntervalSpatialTest_provider φ _ a u).2.2,
    zero_sub, pinnedHeight, ContinuousMap.coe_mk] using ht

/-- The interval-test covariance converges to the two-sided Brownian
covariance, with all spatial products integrable; [BI-7.1]. -/
theorem mollifiedIntervalSpatialTest_covariance_tendsto_provider
    (φ : GaussianAnalysis.RealMollifier) (a b : ℝ) :
    (∀ δ : {d : ℝ // 0 < d},
      Integrable (fun x => (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) (volume : Measure ℝ) ∧
      (∫ x, (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) =
        inner ℝ (φ.intervalTest δ a) (φ.intervalTest δ b)) ∧
    Tendsto (fun δ : {d : ℝ // 0 < d} => φ.intervalTest δ a)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (GaussianAnalysis.orientedIntervalTest a)) ∧
    Tendsto (fun δ : {d : ℝ // 0 < d} =>
      inner ℝ (φ.intervalTest δ a) (φ.intervalTest δ b))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (inner ℝ (GaussianAnalysis.orientedIntervalTest a)
        (GaussianAnalysis.orientedIntervalTest b))) ∧
    inner ℝ (GaussianAnalysis.orientedIntervalTest a)
      (GaussianAnalysis.orientedIntervalTest b) =
        PathLaws.twoSidedBrownianCovariance a b := by
  -- Identify the literal product integral with the L² inner product.
  have hi (δ : {d : ℝ // 0 < d}) :
      Integrable (fun x => (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) ∧
      (∫ x, (mollifiedIntervalSpatialTest φ δ a).1 x *
        (mollifiedIntervalSpatialTest φ δ b).1 x) =
        inner ℝ (φ.intervalTest δ a) (φ.intervalTest δ b) := by
    refine ⟨((φ.tests_memLp_provider δ a).2).integrable_mul
      (φ.tests_memLp_provider δ b).2, ?_⟩
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(φ.tests_coeFn_provider δ a).2,
      (φ.tests_coeFn_provider δ b).2] with x ha hb
    simp only [RCLike.inner_apply, conj_trivial, ha, hb]
    exact mul_comm _ _
  have ht (c : ℝ) : Tendsto (fun δ : {d : ℝ // 0 < d} => φ.intervalTest δ c)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (GaussianAnalysis.orientedIntervalTest c)) := GaussianAnalysis.intervalTest_tendsto φ c
  exact ⟨hi, ht a, (ht a).inner (ht b),
    (GaussianAnalysis.orientedIntervalTest_properties_provider a b).2.2⟩

/-- Pinning the logarithm is continuous and measurable for compact-open
convergence on positive continuous profiles; [BI-7.1]. -/
theorem continuous_pinnedHeight_provider :
    Continuous pinnedHeight ∧ Measurable pinnedHeight := by
  have hc : Continuous pinnedHeight := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have he : Continuous (fun p : PositiveProfile × ℝ => p.1.1 p.2) :=
      continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
    have h0 : Continuous (fun p : PositiveProfile × ℝ => p.1.1 0) :=
      (continuous_eval_const 0).comp (continuous_subtype_val.comp continuous_fst)
    exact (he.log (fun p => (p.1.2 p.2).ne')).sub (h0.log (fun p => (p.1.2 0).ne'))
  exact ⟨hc, hc.measurable⟩

/-- Pathwise exponentiation is continuous and measurable for compact-open
convergence; [BI-7.1]. -/
theorem continuous_initialProfile_zero_provider :
    Continuous (fun H : C(ℝ, ℝ) => initialProfile H 0) ∧
      Measurable (fun H : C(ℝ, ℝ) => initialProfile H 0) := by
  exact ⟨continuous_initialProfile 0, (continuous_initialProfile 0).measurable⟩

/-- Exponentiating the pinned logarithm gives the normalized profile,
and both objects have their prescribed value at zero; [BI-7.1]. -/
theorem initialProfile_pinnedHeight_provider (u : PositiveProfile) :
    initialProfile (pinnedHeight u) 0 = (pinnedProfile u).1 ∧
      pinnedHeight u 0 = 0 ∧ (pinnedProfile u).1 0 = 1 := by
  refine ⟨ContinuousMap.ext fun x => ?_, sub_self _, div_self (u.2 0).ne'⟩
  change Real.exp (Real.log (u.1 x) - Real.log (u.1 0) + 0 * x) = u.1 x / u.1 0
  rw [zero_mul, add_zero, Real.exp_sub, Real.exp_log (u.2 x), Real.exp_log (u.2 0)]

/-- Normalization is continuous and measurable on positive continuous
profiles in the compact-open topology; [BI-7.1]. -/
theorem continuous_pinnedProfile_provider :
    Continuous pinnedProfile ∧ Measurable pinnedProfile := by
  have he : Continuous (fun u : PositiveProfile => (pinnedProfile u).1) := by
    have h := continuous_initialProfile_zero_provider.1.comp continuous_pinnedHeight_provider.1
    exact h.congr (fun u => initialProfile_pinnedHeight_provider u |>.1)
  have hc : Continuous pinnedProfile := he.subtype_mk _
  exact ⟨hc, hc.measurable⟩

/-- The finite evaluation law of the centered Brownian superposition; [BI-7.1]. -/
theorem brownian_pinnedHeight_fin_eval_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (n : ℕ) (a : Fin n → ℝ) :
    IdentDistrib (fun ω i => pinnedHeight (U ω) (a i))
      (fun ω i => S.B ω (a i)) P P := by
  obtain ⟨φ, _⟩ := GaussianAnalysis.exists_realMollifier_provider 1 zero_lt_one
  let δ : ℕ → {d : ℝ // 0 < d} := fun k => ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hδ : Tendsto δ atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => (δ k).property⟩
  let X := fun k ω i => slopePairing (mollifiedIntervalSpatialTest φ (δ k) (a i)) (U ω)
  have hX (k : ℕ) := slopePairing_fin_family_gaussian_provider
    P S Z hZ s t hst U hU n
    (fun i => mollifiedIntervalSpatialTest φ (δ k) (a i))
  have hB := S.brownian.finite_dimensional_laws_provider a
  have hY : Measurable (fun ω i => pinnedHeight (U ω) (a i)) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval (a i)).comp
      (continuous_pinnedHeight_provider.2.comp hU.1)
  -- The pairing limits hold simultaneously for the whole finite vector.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop
      (𝓝 (fun i => pinnedHeight (U ω) (a i))) := Eventually.of_forall fun ω =>
    tendsto_pi_nhds.mpr fun i =>
      (slopePairing_mollifiedIntervalSpatialTest_tendsto_provider φ (U ω) (a i)).comp hδ
  -- K16A supplies the centered Gaussian law; its covariance has the L² limit.
  apply identDistrib_of_centered_gaussian_limit (fun k => (hX k).2.1)
    (fun k i => ⟨((hX k).1 i).2, (hX k).2.2.1 i⟩) hY.aemeasurable hB.1 hB.2.1 hlim
  intro i j
  refine ⟨fun k => ((hX k).2.2.2 i j).2.1, (hB.2.2 i j).1, ?_⟩
  have hc := mollifiedIntervalSpatialTest_covariance_tendsto_provider φ (a i) (a j)
  have ht := hc.2.2.1.comp hδ
  rw [(hB.2.2 i j).2, ← hc.2.2.2]
  apply ht.congr'
  exact Eventually.of_forall fun k =>
    ((hc.1 (δ k)).2).symm.trans (((hX k).2.2.2 i j).2.2).symm

/-- The continuous-path law of the centered Brownian superposition; [BI-7.1]. -/
theorem brownian_pinnedHeight_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1) :
    IdentDistrib (fun ω => pinnedHeight (U ω)) S.B P P := by
  -- Finite evaluations determine the compact-open law.
  apply PathLaws.identDistrib_continuous_of_fin_eval
    (continuous_pinnedHeight_provider.2.comp hU.1).aemeasurable
    S.brownian.aemeasurable_and_zero_provider.1
  exact brownian_pinnedHeight_fin_eval_identDistrib_provider
    P S Z hZ s t hst U hU

/-- The normalized Brownian superposition has the Brownian exponential
profile law in the compact-open topology; [BI-7.1]. -/
theorem brownian_pinnedProfile_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1) :
    IdentDistrib (fun ω => (pinnedProfile (U ω)).1)
      (fun ω => initialProfile (S.B ω) 0) P P := by
  -- Push the height law forward by continuous pathwise exponentiation.
  have h := (brownian_pinnedHeight_identDistrib_provider
    P S Z hZ s t hst U hU).comp
      continuous_initialProfile_zero_provider.2
  simpa only [Function.comp_def, (initialProfile_pinnedHeight_provider _).1] using h

/-- Measurable pinned height and profile versions have the Brownian laws
on one common defining event; [BI-7.1]. -/
theorem exists_brownian_pinnedHeight_profile_law_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧
      (∀ᵐ ω ∂P,
        IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1 ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst
          (pinnedProfile (U ω)).1) ∧
      IdentDistrib (fun ω => pinnedHeight (U ω)) S.B P P ∧
      Measurable (fun ω => pinnedProfile (U ω)) ∧
      IdentDistrib (fun ω => (pinnedProfile (U ω)).1)
        (fun ω => initialProfile (S.B ω) 0) P P := by
  -- K1 constructs a positive version on one common event.
  obtain ⟨U, hUm, hU⟩ := exists_positive_brownian_superposition_version P S Z hZ 0 s t hst
  refine ⟨U, hUm, ?_,
    brownian_pinnedHeight_identDistrib_provider
      P S Z hZ s t hst U ⟨hUm, hU⟩,
    continuous_pinnedProfile_provider.2.comp hUm,
    brownian_pinnedProfile_identDistrib_provider
      P S Z hZ s t hst U ⟨hUm, hU⟩⟩
  filter_upwards [hU] with ω hω
  refine ⟨hω, hω.1, fun x => ?_⟩
  change (U ω).1 x / (U ω).1 0 = _
  rw [hω.2 x, hω.2 0]

/-- Every measurable normalized superposition version has the Brownian
profile law; [BI-7.1]. -/
theorem brownian_centered_normalized_superposition_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω)) :
    IdentDistrib U (fun ω => initialProfile (S.B ω) 0) P P := by
  -- Compare two versions on their common defining event.
  obtain ⟨V, _, hV, _, _, hVlaw⟩ := exists_brownian_pinnedHeight_profile_law_provider
    P S Z hZ s t hst
  have he : U =ᵐ[P] fun ω => (pinnedProfile (V ω)).1 := by
    filter_upwards [hU_profile, hV] with ω hω hVω
    apply ContinuousMap.ext
    intro x
    exact (hω.2 x).trans (hVω.2.2 x).symm
  exact (IdentDistrib.of_ae_eq hU.aemeasurable he).trans hVlaw

end KPZInvariance
