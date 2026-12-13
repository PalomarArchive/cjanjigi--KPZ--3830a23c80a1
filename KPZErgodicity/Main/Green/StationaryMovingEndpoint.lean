module

public import KPZErgodicity.Main.Green.StationaryMean
public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZErgodicity

/-- The pinned spatial difference has the Brownian second moment, by
`stationary_brownian_start_pinned_profile_law` and run
`KM-PROVE-BROWNIAN-EXIT/spatial-approach`. -/
theorem stationary_brownian_start_spatial_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)) (P.prod BM) ∧
    Integrable (fun p => (Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)) ^ 2) (P.prod BM) ∧
    (∫ p, (Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)) ^ 2 ∂P.prod BM) = |x| := by
  -- Evaluate the joint spatial profile law at the deterministic endpoint.
  have hlaw := (stationary_brownian_start_pinned_profile_law P W hW Z hZ BM hBM U hU t).comp
    (ContinuousMap.measurable_eval x)
  -- The Brownian covariance at equal endpoints is the absolute endpoint.
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).2 hBM
  have hm := (PathLaws.isTwoSidedBrownianReal_iff_gaussian_provider.mp hb).2
  have hs := hm.2 x x
  have hs' : Integrable (fun B : C(ℝ, ℝ) => (B x) ^ 2) BM ∧
      (∫ B : C(ℝ, ℝ), (B x) ^ 2 ∂BM) = |x| := by
    simpa [pow_two, PathLaws.twoSidedBrownianCovariance] using hs
  have hlaw2 := hlaw.comp (measurable_id.pow_const 2)
  exact ⟨hlaw.integrable_iff.mpr (hm.1 x).1, hlaw2.integrable_iff.mpr hs'.1,
    hlaw2.integral_eq.trans hs'.2⟩

/-- The pinned spatial difference is integrable and has the Brownian L¹ bound;
`stationary_brownian_start_pinned_profile_law`, run
`KM-PROVE-BROWNIAN-EXIT/spatial-approach`. -/
theorem stationary_brownian_start_spatial_abs_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)) (P.prod BM) ∧
    Integrable (fun p => |Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)|) (P.prod BM) ∧
    (∫ p, |Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)| ∂P.prod BM) ≤ Real.sqrt |x| := by
  have hm := stationary_brownian_start_spatial_second_moment P W hW Z hZ BM hBM U hU t x
  let D : BrownianStartSample Ω → ℝ := fun p =>
    Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)
  have hD : MemLp D 2 (P.prod BM) :=
    (memLp_two_iff_integrable_sq hm.1.aestronglyMeasurable).mpr hm.2.1
  -- Cauchy–Schwarz against one on the probability product.
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := P.prod BM)
    (f := D) (g := fun _ : BrownianStartSample Ω => (1 : ℝ)) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hD)
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp (fun _ : BrownianStartSample Ω => (1 : ℝ)) 2 (P.prod BM)))
  refine ⟨hm.1, hm.1.abs, ?_⟩
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two,
    integral_const, probReal_univ, one_smul, Real.one_rpow, ← Real.sqrt_eq_rpow,
    one_pow, Real.sqrt_one, sq_abs, D, hm.2.2] using hc

/-- The pinned spatial L¹ estimate is uniform over deterministic times and
endpoints in a linear window; `stationary_brownian_start_pinned_profile_law`,
run `KM-PROVE-BROWNIAN-EXIT/spatial-approach`. -/
theorem stationary_brownian_start_spatial_normalized_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : Set.Ici (0 : ℝ)) (x C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n)
    (hx : |x| ≤ C * n) :
    (∫ p, |Real.log (brownianStartValue 0 (U p) t t.2 x) -
      Real.log (brownianStartValue 0 (U p) t t.2 0)| ∂P.prod BM) / n ≤
      Real.sqrt C / Real.sqrt n := by
  -- Apply the pointwise estimate and simplify the square root of the window.
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have h := (stationary_brownian_start_spatial_abs_bound P W hW Z hZ BM hBM U hU t x).2.2
  calc
    _ ≤ Real.sqrt |x| / n := div_le_div_of_nonneg_right h hnpos.le
    _ ≤ Real.sqrt (C * n) / n := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx) hnpos.le
    _ = Real.sqrt C / Real.sqrt n := by
      rw [Real.sqrt_mul hC]
      field_simp
      rw [Real.sq_sqrt hnpos.le]

/-- Normalized pinned spatial differences vanish in L¹ along deterministic
linear-window endpoints; `stationary_brownian_start_pinned_profile_law`, run
`KM-PROVE-BROWNIAN-EXIT/spatial-approach`. -/
theorem stationary_brownian_start_spatial_normalized_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : ℕ → Set.Ici (0 : ℝ)) (x : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ᶠ n in Filter.atTop, |x n| ≤ C * n) :
    Filter.Tendsto (fun n : ℕ =>
      (∫ p, |Real.log (brownianStartValue 0 (U p) (t n) (t n).2 (x n)) -
        Real.log (brownianStartValue 0 (U p) (t n) (t n).2 0)| ∂P.prod BM) / n)
      Filter.atTop (nhds 0) := by
  -- The reciprocal square root tends to zero; the zero index is a finite prefix.
  have hlim : Filter.Tendsto (fun n : ℕ => Real.sqrt C / Real.sqrt n)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul (Real.sqrt C)
    simpa [div_eq_mul_inv] using h
  apply squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall fun n => div_nonneg
      (integral_nonneg fun _ => abs_nonneg _) (Nat.cast_nonneg n)
  · filter_upwards [hx, Filter.eventually_ge_atTop 1] with n hxn hn
    exact stationary_brownian_start_spatial_normalized_bound P W hW Z hZ BM hBM U hU
      (t n) (x n) C hC n hn hxn

end KPZErgodicity
