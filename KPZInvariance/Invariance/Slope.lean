module

public import KPZInvariance.Mollified.Regularity
public import KPZInvariance.StateSpace.Slice
public import GaussianAnalysis.Characterization.Stein
public import KPZInvariance.Cancellation.Error
public import KPZInvariance.Invariance.SlopeAux
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import KPZInvariance.Frozen.BI.K16aSlope.SpatialTestL2

@[expose] public section

/-!
# Limiting Stein identity and centered Gaussian slope law

The L² realization of spatial tests identifies the coefficient and covariance
in [BI-2.3], [BI-6.2]. The finite-scale matched identity, normalized J error,
and coupled L¹ pairing limit give the limiting Stein identity. A9 then gives
the scalar and finite-family Gaussian laws, including degenerate variances.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-! ### Spatial tests in L2, [BI-2.3], [BI-6.2] -/



/-- The L2 realization agrees a.e. with the original spatial test;
[BI-2.3], [BI-6.2]. -/
theorem spatialTestL2_coeFn_provider (f : SpatialTestFunction) :
    (spatialTestL2 f : ℝ → ℝ) =ᵐ[volume] f.1 :=
  MemLp.coeFn_toLp _

/-- The L2 covariance is the absolutely integrable spatial product
`∫ f g` of [BI-2.3]. -/
theorem spatialTestL2_inner_provider (f g : SpatialTestFunction) :
    Integrable (fun x => f.1 x * g.1 x) (volume : Measure ℝ) ∧
      inner ℝ (spatialTestL2 f) (spatialTestL2 g) =
        ∫ x, f.1 x * g.1 x := by
  refine ⟨(f.2.1.continuous.mul g.2.1.continuous).integrable_of_hasCompactSupport
    f.2.2.mul_right, ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialTestL2_coeFn_provider f, spatialTestL2_coeFn_provider g] with x hf hg
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hf, hg]
  exact mul_comm _ _

/-- The squared L2 norm is the absolutely integrable coefficient
`∫ f²` of the limiting Stein identity [BI-6.2]. -/
theorem spatialTestL2_norm_sq_provider (f : SpatialTestFunction) :
    Integrable (fun x => f.1 x ^ 2) (volume : Measure ℝ) ∧
      ‖spatialTestL2 f‖ ^ 2 = ∫ x, f.1 x ^ 2 := by
  have h := spatialTestL2_inner_provider f f
  constructor
  · simpa only [pow_two] using h.1
  · rw [← real_inner_self_eq_norm_sq, h.2]
    simp only [pow_two]

/-- The deterministic coefficient tends to the squared spatial L² norm,
by strong convergence of the covariance approximate identity; [BI-6.2]. -/
theorem steinCoefficient_tendsto (φ : GaussianAnalysis.RealMollifier)
    (f : SpatialTestFunction) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => steinCoefficient φ ε f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (‖spatialTestL2 f‖ ^ 2)) := by
  have he (ε : {a : ℝ // 0 < a}) : steinCoefficient φ ε f =
      inner ℝ (spatialTestL2 f) (φ.convolveL2 ε (φ.convolveL2 ε (spatialTestL2 f))) := by
    rw [steinCoefficient, L2.inner_def]
    have hc := (φ.convolveL2_covariance_coeFn_provider ε (spatialTestL2 f)).2.2
    have hcongr := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
      (EventuallyEq.rfl : φ.covariance ε =ᵐ[volume] φ.covariance ε)
      (spatialTestL2_coeFn_provider f)
    rw [hcongr] at hc
    apply integral_congr_ae
    filter_upwards [spatialTestL2_coeFn_provider f, hc] with x hf hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hf, hx, mul_comm]
  simpa only [he, real_inner_self_eq_norm_sq] using
    (tendsto_const_nhds : Tendsto (fun _ : {a : ℝ // 0 < a} => spatialTestL2 f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (spatialTestL2 f))).inner
      (𝕜 := ℝ) ((φ.convolveL2_tendsto_provider (spatialTestL2 f)).2)

/-- The L² realization commutes with finite linear combinations of spatial
smooth tests; [BI-6.2]. -/
theorem spatialTestL2_fin_sum {n : ℕ} (a : Fin n → ℝ)
    (f : Fin n → SpatialTestFunction) :
    spatialTestL2 ⟨fun x => ∑ i, a i * (f i).1 x,
      spatialTestFunction_fin_sum a f⟩ = ∑ i, a i • spatialTestL2 (f i) := by
  apply Lp.ext
  have hs := Lp.coeFn_finsetSum Finset.univ (fun i => a i • spatialTestL2 (f i))
  have ht := ae_all_iff.mpr (fun i => (Lp.coeFn_smul (a i) (spatialTestL2 (f i))).trans
    ((spatialTestL2_coeFn_provider (f i)).fun_comp (fun x => a i * x)))
  filter_upwards [spatialTestL2_coeFn_provider ⟨_, spatialTestFunction_fin_sum a f⟩,
    hs, ht] with x hx hsum hterm
  rw [hx, hsum]
  simp only [Finset.sum_apply, Function.comp_apply] at hterm ⊢
  exact Finset.sum_congr rfl (fun i _ => (hterm i).symm)

/-- The limiting slope Stein identity of [BI-6.2]. -/
theorem slopePairing_stein_identity_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (f : SpatialTestFunction) :
    (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((U ω).1 x))) ∧
    Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((U q.2).1 q.1))
      ((volume : Measure ℝ).prod P) ∧
    Integrable (fun ω => slopePairing f (U ω)) P ∧
    GaussianAnalysis.satisfies_stein_identity
      (fun ω => slopePairing f (U ω)) 0
      ⟨‖spatialTestL2 f‖ ^ 2, sq_nonneg _⟩ P := by
  classical
  let T : ℝ≥0 := ⟨t - s, sub_nonneg.mpr hst.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr hst
  have ht : s + T = t := by change s + (t - s) = t; ring
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨ι, hι, ⟨b⟩⟩ := GaussianAnalysis.exists_countable_hilbertBasis
    (H := Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
  let : Countable ι := hι
  let : Encodable ι := Encodable.ofCountable ι
  obtain ⟨φ, _⟩ := GaussianAnalysis.exists_realMollifier_provider 1 zero_lt_one
  obtain ⟨ν₀, hν, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  let ν : StandardWienerLaw := ⟨ν₀, hν⟩
  -- Choose the finite-scale physical versions before selecting any test.
  have hex (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :=
    exists_approximate_stein_identity_provider P S b φ ε hε s T hT ν
  let V (ε : {a : ℝ // 0 < a}) : Ω → PositiveProfile :=
    if hε : ε.1 ≤ 1 then (hex ε hε).choose else U
  let E (ε : {a : ℝ // 0 < a}) : (ℝ × ℝ) × Ω → ℝ :=
    if hε : ε.1 ≤ 1 then (hex ε hε).choose_spec.choose else fun _ => 0
  have ha (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) := (hex ε hε).choose_spec.choose_spec
  have hV (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      IsMollifiedPartitionVersion P S b φ ε s T ν (V ε) := by
    dsimp only [V]
    rw [dite_eq_left hε]
    exact ⟨(ha ε hε).1.1, (ha ε hε).1.2.2⟩
  have hU' : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s (s + T)
        (lt_add_of_pos_right s hT) (U ω).1 := by simpa only [ht] using hU
  obtain ⟨hV_integrable, hpath_integrable, hjoint_integrable, hY_integrable, hpairing⟩ :=
    slopePairing_tendsto_L1_provider P S b φ s T hT ν Z hZ V U hV hU' f
  let l := comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))
  let : NeBot l := comap_coe_neBot_of_le_principal
    (show 𝓝[>] (0 : ℝ) ≤ 𝓟 (Ioi 0) from inf_le_right)
  have hsmall : ∀ᶠ ε : {a : ℝ // 0 < a} in l, ε.1 ≤ 1 := by
    have he : Tendsto (Subtype.val : {a : ℝ // 0 < a} → ℝ) l (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    exact (he.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)
  have hiV (ε) : Integrable (fun ω => slopePairing f (V ε ω)) P := by
    by_cases hε : ε.1 ≤ 1
    · exact (hV_integrable ε hε).2.1
    · simpa only [V, dite_eq_right hε] using hY_integrable
  refine ⟨hpath_integrable, hjoint_integrable, hY_integrable, ?_⟩
  intro F hF
  obtain ⟨N, hN⟩ := hF.2
  have hN0 : 0 ≤ N := (norm_nonneg (F 0)).trans (hN 0).1
  have hint := GaussianAnalysis.integrable_stein_terms_provider 0 hY_integrable hF
  refine ⟨hint.1, hint.2, ?_⟩
  simp only [sub_zero]
  change (∫ ω, slopePairing f (U ω) * F (slopePairing f (U ω)) ∂P) =
    ‖spatialTestL2 f‖ ^ 2 * (∫ ω, deriv F (slopePairing f (U ω)) ∂P)
  -- K13's absolute J bound is integrated against the fixed compact tests.
  obtain ⟨C, hC, hb⟩ := normalized_error_bound_provider T hT φ
  have hbE (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ × ℝ) :
      (∫ ω, |E ε (x, ω)| ∂P) ≤
        C * Real.exp (C * (|x.1| + |x.2|)) * Real.sqrt ε.1 := by
    have he : IsPathFunctionalJExpectationVersion S b φ ε s T ν (E ε) := by
      dsimp only [E]
      rw [dite_eq_left hε]
      exact (ha ε hε).2.1
    have heq := pathFunctionalJ_version_abs_expectation_eq P S b φ ε hε s T hT ν (E ε) he ![x.1, x.2]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Prod.mk.eta] using
      heq.trans_le (hb Ω ι P S b ε hε s ν ![x.1, x.2]).2.2.2.2.2.1
  let B (x : ℝ × ℝ) := |f.1 x.1 * deriv f.1 x.2| *
    (N * C * Real.exp (C * (|x.1| + |x.2|)))
  have hiB : Integrable B ((volume : Measure ℝ).prod volume) := by
    have hi₁ : Integrable (fun x => |f.1 x| * Real.exp (C * |x|)) :=
      (f.2.1.continuous.abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).integrable_of_hasCompactSupport
        f.2.2.abs.mul_right
    have hi₂ : Integrable (fun x => |deriv f.1 x| * Real.exp (C * |x|)) :=
      ((f.2.1.continuous_deriv (by simp)).abs.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).integrable_of_hasCompactSupport
          f.2.2.deriv.abs.mul_right
    convert (hi₁.mul_prod hi₂).const_mul (N * C) using 1
    funext x
    dsimp only [B]
    rw [mul_add, Real.exp_add, abs_mul]
    ring
  let R (ε : {a : ℝ // 0 < a}) := ∫ x : ℝ × ℝ,
    f.1 x.1 * deriv f.1 x.2 *
      (∫ ω, deriv F (slopePairing f (V ε ω)) * E ε (x, ω) ∂P)
      ∂(volume : Measure ℝ).prod volume
  have hRbound (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      ‖R ε‖ ≤ (∫ x, B x ∂(volume : Measure ℝ).prod volume) * Real.sqrt ε.1 := by
    have haf := ((ha ε hε).2.2.2 f).2.2 F hF
    have hVeq : V ε = (hex ε hε).choose := dite_eq_left hε
    have hEeq : E ε = (hex ε hε).choose_spec.choose := dite_eq_left hε
    simp only [← hVeq, ← hEeq] at haf
    have hEmeas : Measurable (E ε) := by
      rw [hEeq]
      exact (ha ε hε).2.1.1
    have hie (x : ℝ × ℝ) : Integrable (fun ω => |E ε (x, ω)|) P := by
      have hm : Measurable (fun ω => E ε (x, ω)) :=
        hEmeas.comp (measurable_const.prodMk measurable_id)
      have hma : AEStronglyMeasurable (fun ω => |E ε (x, ω)|) P := by
        simpa only [Function.comp_def] using
          (continuous_abs.measurable.comp hm).aestronglyMeasurable
      apply Integrable.of_bound
        hma
        (1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε)
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        rw [hEeq]
        exact (ha ε hε).2.2.1 x.1 x.2 ω
    calc
      _ ≤ ∫ x : ℝ × ℝ, ‖f.1 x.1 * deriv f.1 x.2 *
          (∫ ω, deriv F (slopePairing f (V ε ω)) * E ε (x, ω) ∂P)‖
          ∂(volume : Measure ℝ).prod volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B x * Real.sqrt ε.1 ∂(volume : Measure ℝ).prod volume := by
        apply integral_mono haf.2.2.2.2.1.norm (hiB.mul_const _)
        intro x
        dsimp only
        rw [norm_mul, Real.norm_eq_abs (f.1 x.1 * deriv f.1 x.2)]
        have hinner : ‖∫ ω, deriv F (slopePairing f (V ε ω)) * E ε (x, ω) ∂P‖ ≤
            N * (C * Real.exp (C * (|x.1| + |x.2|)) * Real.sqrt ε.1) := by
          calc
            _ ≤ ∫ ω, ‖deriv F (slopePairing f (V ε ω)) * E ε (x, ω)‖ ∂P := norm_integral_le_integral_norm _
            _ ≤ ∫ ω, N * |E ε (x, ω)| ∂P :=
              integral_mono (haf.2.2.1 x).norm ((hie x).const_mul N) (fun ω => by
                rw [norm_mul, Real.norm_eq_abs (E ε (x, ω))]
                exact mul_le_mul_of_nonneg_right (hN _).2 (abs_nonneg _))
            _ = N * (∫ ω, |E ε (x, ω)| ∂P) := integral_const_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hbE ε hε x) hN0
        have hh := mul_le_mul_of_nonneg_left hinner (abs_nonneg (f.1 x.1 * deriv f.1 x.2))
        dsimp only [B]
        convert hh using 1
        ring
      _ = _ := integral_mul_const _ _
  have hR : Tendsto R l (𝓝 0) := by
    apply squeeze_zero_norm' (hsmall.mono fun ε hε => hRbound ε hε)
    have he : Tendsto (Subtype.val : {a : ℝ // 0 < a} → ℝ) l (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero, mul_zero] using he.sqrt.const_mul
      (∫ x, B x ∂(volume : Measure ℝ).prod volume)
  -- The deterministic approximate identity gives the limiting coefficient.
  have hcoefficient := steinCoefficient_tendsto φ f
  -- The coupled pairings converge in L¹; bounded continuous F' gives the right term.
  have hright : Tendsto (fun ε => ∫ ω, deriv F (slopePairing f (V ε ω)) ∂P) l
      (𝓝 (∫ ω, deriv F (slopePairing f (U ω)) ∂P)) := by
    simpa only [one_mul] using integral_weight_mul_comp_tendsto_of_L1 P
      (fun ε ω => slopePairing f (V ε ω)) (fun ω => slopePairing f (U ω))
      (fun _ => 1) hiV hY_integrable (integrable_const 1) hpairing
      (deriv F) (hF.1.continuous_deriv le_rfl) N (fun y => (hN y).2)
  let Yε := fun ε ω => slopePairing f (V ε ω)
  let Y := fun ω => slopePairing f (U ω)
  have hFi (i) := hF.1.continuous.comp_aestronglyMeasurable (hiV i).aestronglyMeasurable
  have hFY := hF.1.continuous.comp_aestronglyMeasurable hY_integrable.aestronglyMeasurable
  have hi (i) : Integrable (fun ω => (Yε i ω - Y ω) * F (Yε i ω)) P :=
    ((hiV i).sub hY_integrable).mul_bdd (hFi i) (ae_of_all _ fun ω => (hN _).1)
  -- The factor Yεᵢ - Y is controlled directly by its L¹ norm.
  have hd : Tendsto (fun i => ∫ ω, (Yε i ω - Y ω) * F (Yε i ω) ∂P) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => (∫ ω, |Yε i ω - Y ω| ∂P) * N) ?_
      (by simpa only [zero_mul] using hpairing.mul_const N)
    intro i
    calc
      _ ≤ ∫ ω, ‖(Yε i ω - Y ω) * F (Yε i ω)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |Yε i ω - Y ω| * N ∂P :=
        integral_mono (hi i).norm (((hiV i).sub hY_integrable).abs.mul_const N)
          (fun ω => by
            rw [norm_mul, Real.norm_eq_abs (Yε i ω - Y ω)]
            exact mul_le_mul_of_nonneg_left (hN _).1 (abs_nonneg _))
      _ = _ := integral_mul_const N _
  -- Truncate the fixed factor on |Y| ≤ M before passing to the limit.
  let A (M : ℕ) : Set Ω := {ω | |Y ω| ≤ (M : ℝ)}
  have hYm : Measurable Y := measurable_slopePairing_version f U hU.1
  have hAm (M : ℕ) : MeasurableSet (A M) :=
    measurableSet_le (continuous_abs.measurable.comp hYm) measurable_const
  have hcut_integrable (M : ℕ) : Integrable ((A M).indicator Y) P := by
    apply Integrable.of_bound (hYm.aestronglyMeasurable.indicator (hAm M)) M
    exact ae_of_all _ fun ω => by
      by_cases hω : ω ∈ A M
      · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs]
        exact hω
      · simp only [Set.indicator_of_notMem hω, norm_zero, Nat.cast_nonneg]
  have hcut (M : ℕ) : Tendsto
      (fun ε => ∫ ω, (A M).indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) l (𝓝 0) := by
    have hw := integral_weight_mul_comp_tendsto_of_L1 P Yε Y ((A M).indicator Y)
      hiV hY_integrable (hcut_integrable M) hpairing F hF.1.continuous N
      (fun y => (hN y).1)
    have he (ε) : (∫ ω, (A M).indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) =
        (∫ ω, (A M).indicator Y ω * F (Yε ε ω) ∂P) -
          ∫ ω, (A M).indicator Y ω * F (Y ω) ∂P := by
      simp_rw [mul_sub]
      exact integral_sub
        ((hcut_integrable M).mul_bdd (hFi ε) (ae_of_all _ fun ω => (hN _).1))
        ((hcut_integrable M).mul_bdd hFY
          (ae_of_all _ fun ω => (hN _).1))
    simpa only [he, sub_self] using hw.sub_const (∫ ω, (A M).indicator Y ω * F (Y ω) ∂P)
  -- The complementary expectation is at most 2‖F‖∞ times the integrable tail.
  let tail (M : ℕ) := (A M)ᶜ.indicator (fun ω => |Y ω|)
  have htail : Tendsto (fun M => ∫ ω, tail M ω ∂P) atTop (𝓝 0) := by
    have ht : Tendsto (fun M => ∫ ω, tail M ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun ω => |Y ω|)
      · intro M
        exact hY_integrable.abs.aestronglyMeasurable.indicator (hAm M).compl
      · exact hY_integrable.abs
      · intro M
        exact ae_of_all _ fun ω => by
          by_cases hω : ω ∈ (A M)ᶜ
          · simp only [tail, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_abs, le_refl]
          · simp only [tail, Set.indicator_of_notMem hω, norm_zero, abs_nonneg]
      · apply ae_of_all
        intro ω
        obtain ⟨m, hm⟩ := exists_nat_gt |Y ω|
        apply (tendsto_congr' ((eventually_ge_atTop m).mono fun M hM => ?_)).mpr
          tendsto_const_nhds
        change (A M)ᶜ.indicator (fun ω => |Y ω|) ω = 0
        apply Set.indicator_of_notMem
        intro hnot
        exact hnot (hm.le.trans (Nat.cast_le.mpr hM))
    simpa only [integral_zero] using ht
  have hdiff_integrable (ε) : Integrable (fun ω => Y ω * (F (Yε ε ω) - F (Y ω))) P :=
    hY_integrable.mul_bdd ((hFi ε).sub hFY)
      (ae_of_all _ fun ω => (norm_sub_le _ _).trans (add_le_add (hN _).1 (hN _).1))
  have htail_bound (M : ℕ) (ε) :
      ‖∫ ω, (A M)ᶜ.indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P‖ ≤
        (2 * N) * ∫ ω, tail M ω ∂P := by
    calc
      _ ≤ ∫ ω, ‖(A M)ᶜ.indicator Y ω * (F (Yε ε ω) - F (Y ω))‖ ∂P :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (2 * N) * tail M ω ∂P := by
        apply integral_mono
          (by simpa only [Set.indicator_mul_left] using
            ((hdiff_integrable ε).indicator (hAm M).compl).norm)
          ((hY_integrable.abs.indicator (hAm M).compl).const_mul _)
        intro ω
        by_cases hω : ω ∈ (A M)ᶜ
        · simp only [Set.indicator_of_mem hω, norm_mul, Real.norm_eq_abs]
          calc
            _ ≤ |Y ω| * (N + N) := mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add (hN _).1 (hN _).1)) (abs_nonneg _)
            _ = _ := by ring
        · simp only [Set.indicator_of_notMem hω, zero_mul, norm_zero, mul_zero, le_refl]
      _ = _ := integral_const_mul _ _
  -- First pass to the limit on the bounded set, then send M to infinity.
  have hfixed : Tendsto (fun ε => ∫ ω, Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    have ht0 : Tendsto (fun M => (2 * N) * ∫ ω, tail M ω ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero] using htail.const_mul (2 * N)
    obtain ⟨M, hM⟩ := (ht0.eventually
      (gt_mem_nhds (half_pos hr))).exists
    have hsmall_cut := (Metric.tendsto_nhds.mp (hcut M) (r / 2) (half_pos hr))
    filter_upwards [hsmall_cut] with ε hε
    have he : (∫ ω, Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) =
        (∫ ω, (A M).indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) +
          ∫ ω, (A M)ᶜ.indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P := by
      calc
        _ = (∫ ω in A M, Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) +
            ∫ ω in (A M)ᶜ, Y ω * (F (Yε ε ω) - F (Y ω)) ∂P :=
          (integral_add_compl (hAm M) (hdiff_integrable ε)).symm
        _ = _ := by
          rw [← integral_indicator (hAm M), ← integral_indicator (hAm M).compl]
          simp only [Set.indicator_mul_left]
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖∫ ω, (A M).indicator Y ω * (F (Yε ε ω) - F (Y ω)) ∂P‖ +
          (2 * N) * ∫ ω, tail M ω ∂P := add_le_add le_rfl (htail_bound M ε)
      _ < r / 2 + r / 2 := add_lt_add (by simpa only [dist_zero_right] using hε) hM
      _ = r := add_halves r
  have hleft : Tendsto (fun ε => ∫ ω, Yε ε ω * F (Yε ε ω) ∂P) l
      (𝓝 (∫ ω, Y ω * F (Y ω) ∂P)) := by
    have he (ε) : (∫ ω, Yε ε ω * F (Yε ε ω) ∂P) =
        (∫ ω, (Yε ε ω - Y ω) * F (Yε ε ω) ∂P) +
          (∫ ω, Y ω * (F (Yε ε ω) - F (Y ω)) ∂P) +
            ∫ ω, Y ω * F (Y ω) ∂P := by
      have hiYF : Integrable (fun ω => Y ω * F (Y ω)) P :=
        hY_integrable.mul_bdd hFY
          (ae_of_all _ fun ω => (hN _).1)
      calc
        _ = ∫ ω, ((Yε ε ω - Y ω) * F (Yε ε ω) +
            Y ω * (F (Yε ε ω) - F (Y ω))) + Y ω * F (Y ω) ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun ω => by ring
        _ = _ := (integral_add ((hi ε).add (hdiff_integrable ε)) hiYF).trans
          (congrArg (· + ∫ ω, Y ω * F (Y ω) ∂P) (integral_add (hi ε) (hdiff_integrable ε)))
    simpa only [he, zero_add] using (hd.add hfixed).add_const (∫ ω, Y ω * F (Y ω) ∂P)
  have hid : ∀ᶠ ε in l,
      (∫ ω, slopePairing f (V ε ω) * F (slopePairing f (V ε ω)) ∂P) =
        steinCoefficient φ ε f * (∫ ω, deriv F (slopePairing f (V ε ω)) ∂P) - R ε := by
    filter_upwards [hsmall] with ε hε
    have hh := (((ha ε hε).2.2.2 f).2.2 F hF).2.2.2.2.2
    simpa only [V, E, dite_eq_left hε, R] using hh
  -- Uniqueness of the limit completes the limiting Stein identity.
  exact tendsto_nhds_unique hleft
    ((tendsto_congr' hid).mpr (by
      simpa only [sub_zero] using (hcoefficient.mul hright).sub hR))

/-- The centered scalar Gaussian slope law of [BI-6.2]. -/
theorem slopePairing_hasLaw_gaussianReal_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (f : SpatialTestFunction) :
    Integrable (fun ω => slopePairing f (U ω)) P ∧
    HasLaw (fun ω => slopePairing f (U ω))
      (gaussianReal 0 ⟨‖spatialTestL2 f‖ ^ 2, sq_nonneg _⟩) P := by
  have h := slopePairing_stein_identity_provider P S Z hZ s t hst U hU f
  exact ⟨h.2.2.1, (GaussianAnalysis.hasLaw_gaussianReal_iff_stein_provider _ _ _).2
    ⟨h.2.2.1, h.2.2.2⟩⟩

/-- The joint centered Gaussian slope law of [BI-6.2] and [BI-2.3]. -/
theorem slopePairing_fin_family_gaussian_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (n : ℕ) (f : Fin n → SpatialTestFunction) :
    (∀ i, (∀ ω, Integrable (fun x => deriv (f i).1 x * Real.log ((U ω).1 x))) ∧
      Integrable (fun ω => slopePairing (f i) (U ω)) P) ∧
    HasGaussianLaw (fun ω i => slopePairing (f i) (U ω)) P ∧
    (∀ i, (∫ ω, slopePairing (f i) (U ω) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun x => (f i).1 x * (f j).1 x) (volume : Measure ℝ) ∧
      Integrable (fun ω => slopePairing (f i) (U ω) * slopePairing (f j) (U ω)) P ∧
      (∫ ω, slopePairing (f i) (U ω) * slopePairing (f j) (U ω) ∂P) =
        ∫ x, (f i).1 x * (f j).1 x := by
  classical
  have hi (i : Fin n) := slopePairing_stein_identity_provider
    P S Z hZ s t hst U hU (f i)
  -- The source applies its scalar argument to all linear combinations.
  have hs (a : Fin n → ℝ) : GaussianAnalysis.satisfies_stein_identity
      (fun ω => ∑ i, a i * slopePairing (f i) (U ω)) 0
      ⟨‖∑ i, a i • spatialTestL2 (f i)‖ ^ 2, sq_nonneg _⟩ P := by
    have h := (slopePairing_stein_identity_provider P S Z hZ s t hst U hU
      ⟨fun x => ∑ i, a i * (f i).1 x, spatialTestFunction_fin_sum a f⟩).2.2.2
    simpa only [slopePairing_fin_sum, spatialTestL2_fin_sum] using h
  have hg := GaussianAnalysis.hasGaussianLaw_fin_family_of_stein_provider
    (fun i ω => slopePairing (f i) (U ω)) (fun i => spatialTestL2 (f i))
    (fun i => (hi i).2.2.1) hs
  refine ⟨fun i => ⟨(hi i).1, (hi i).2.2.1⟩, hg.1, hg.2.1, fun i j => ?_⟩
  -- The L² inner product is the source's absolutely integrable spatial product.
  have hc := spatialTestL2_inner_provider (f i) (f j)
  exact ⟨hc.1, (hg.2.2 i j).1, (hg.2.2 i j).2.trans hc.2⟩

end KPZInvariance
