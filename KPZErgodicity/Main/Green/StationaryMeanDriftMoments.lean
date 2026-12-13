module

public import KPZErgodicity.Main.Green.StationaryMeanDeterministicDrift

@[expose] public section

/-! # Moments of the initial tested mass and deterministic drift

Source labels: `SHE`, `lm:stat`, lane B repair 1. All Brownian integrals
below use the original initial path and the actual positive test.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity.StationaryMean

/-- A strictly positive continuous test has a positive minimum on the unit
interval `[-1,1]` used to bound its initial mass from below; `SHE`, lane B repair 1. -/
theorem test_pos_lower_bound_on_unit
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc (-1 : ℝ) 1, m ≤ φ x := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) φ.continuous.continuousOn
  exact ⟨φ x, hφpos x, hx⟩

private theorem compact_brownian_exponential_mixture
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (q : ℝ) :
    let ν := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc (-1) 1)
    Integrable (fun v : C(ℝ, ℝ) × ℝ => Real.exp (q * v.1 v.2)) (BM.prod ν) := by
  dsimp only
  let ν := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc (-1) 1)
  have : IsProbabilityMeasure ν := by
    constructor
    norm_num [ν, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ => Real.exp (q * v.1 v.2)) :=
    (continuous_eval.measurable.const_mul q).exp
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => (hb.integrable_exp_mul_eval_provider q x).1, ?_⟩
  have hmean (x : ℝ) : (∫ B, ‖Real.exp (q * B x)‖ ∂BM) =
      Real.exp (q ^ 2 * |x| / 2) := by
    simp only [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (hb.integrable_exp_mul_eval_provider q x).2
  simp_rw [hmean]
  exact ((by fun_prop : Continuous (fun x : ℝ => Real.exp (q ^ 2 * |x| / 2))).integrableOn_Icc).smul_measure (by norm_num)

/-- Every negative moment of the actual initial tested mass is finite.
The proof restricts to `[-1,1]`, uses the minimum of the given test, and
applies inverse Jensen under normalized restricted Lebesgue measure;
`SHE`, `lm:stat`, lane B repair 1. Spatial integrability is retained. -/
theorem brownian_initial_tested_mass_inverse_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x)
    (a A : ℝ) (ha : 0 < a) (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (r : ℝ) (hr : 0 < r) :
    (∀ᵐ p : BrownianStartSample Ω ∂P.prod BM,
      Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
        0 < ∫ x, φ x * Real.exp (p.2 x)) ∧
    Integrable (fun p : BrownianStartSample Ω =>
      (∫ x, φ x * Real.exp (p.2 x)) ^ (-r)) (P.prod BM) := by
  let ν := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc (-1) 1)
  have : IsProbabilityMeasure ν := by
    constructor
    norm_num [ν, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let Y := fun B : C(ℝ, ℝ) => ∫ x, Real.exp (B x) ∂ν
  let X₀ := fun B : C(ℝ, ℝ) => ∫ x, φ x * Real.exp (B x)
  have hYint (B : C(ℝ, ℝ)) : Integrable (fun x => Real.exp (B x)) ν :=
    ((Real.continuous_exp.comp B.continuous).integrableOn_Icc).smul_measure (by norm_num)
  have hYpos (B : C(ℝ, ℝ)) : 0 < Y B := integral_exp_pos (hYint B)
  -- Normalize the restriction before applying Jensen to the Brownian exponential.
  have hYm : Measurable Y :=
    continuous_eval.measurable.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hpow : Integrable (fun B => Y B ^ (-r)) BM := by
    apply (integrable_rpow_mixture BM ν (fun v => Real.exp (v.1 v.2)) Y
      hYm.aemeasurable (-r) (Or.inl (neg_neg_of_pos hr))
      (ae_of_all _ fun B => ⟨hYint B, hYpos B, rfl⟩)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => Real.exp_pos _) ?_).1
    have heq (v : C(ℝ, ℝ) × ℝ) : Real.exp (v.1 v.2) ^ (-r) =
        Real.exp ((-r) * v.1 v.2) := by rw [← Real.exp_mul, mul_comm]
    simpa only [heq] using compact_brownian_exponential_mixture BM hBM (-r)
  -- The actual test dominates its own positive minimum on the unit interval.
  obtain ⟨m, hm, hmin⟩ := test_pos_lower_bound_on_unit φ hφpos
  have hdomain := KPZErgodicity.brownian_initial_tested_mass_domain BM hBM φ hφpos a A ha hφ
  have hlower : ∀ᵐ B ∂BM, (2 * m) * Y B ≤ X₀ B := by
    filter_upwards [hdomain] with B hB
    have hunit : IntegrableOn (fun x => Real.exp (B x)) (Icc (-1 : ℝ) 1) volume :=
      (Real.continuous_exp.comp B.continuous).integrableOn_Icc
    have htest := hB.1.restrict (s := Icc (-1 : ℝ) 1)
    have hcompact : m * (∫ x in Icc (-1 : ℝ) 1, Real.exp (B x)) ≤
        ∫ x in Icc (-1 : ℝ) 1, φ x * Real.exp (B x) := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hunit.const_mul m) htest
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_le_mul_of_nonneg_right (hmin x hx) (Real.exp_nonneg _)
    have hfull := setIntegral_le_integral (s := Icc (-1 : ℝ) 1) hB.1
      (ae_of_all _ fun x => mul_nonneg (hφpos x).le (Real.exp_nonneg _))
    have hscale : (2 * m) * Y B =
        m * (∫ x in Icc (-1 : ℝ) 1, Real.exp (B x)) := by
      simp only [Y, ν, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]
      ring
    exact hscale.trans_le (hcompact.trans hfull)
  -- Negative powers reverse this lower bound; the compact Jensen bound is integrable.
  have hX₀m : Measurable X₀ :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      continuous_eval.measurable.exp).stronglyMeasurable.integral_prod_right'.measurable
  have hXpow : Integrable (fun B => X₀ B ^ (-r)) BM := by
    apply (hpow.const_mul ((2 * m) ^ (-r))).mono'
      (hX₀m.pow_const (-r)).aestronglyMeasurable
    filter_upwards [hdomain, hlower] with B hB hlow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hB.2.le _)]
    calc
      X₀ B ^ (-r) ≤ ((2 * m) * Y B) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos two_pos hm) (hYpos B))
          hlow (neg_nonpos.mpr hr.le)
      _ = (2 * m) ^ (-r) * Y B ^ (-r) :=
        Real.mul_rpow (mul_pos two_pos hm).le (hYpos B).le
  exact ⟨(Measure.quasiMeasurePreserving_snd.ae hdomain), hXpow.comp_snd P⟩

private theorem damped_brownian_exponential_integrable
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q : ℝ) (hq : q ^ 2 / 2 ≤ 6 * q) :
    Integrable (fun v : C(ℝ, ℝ) × ℝ =>
      Real.exp (q * (v.1 v.2 - 6 * |v.2|))) (BM.prod ν) := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ =>
      Real.exp (q * (v.1 v.2 - 6 * |v.2|))) := by fun_prop
  have he (B : C(ℝ, ℝ)) (x : ℝ) :
      Real.exp (q * (B x - 6 * |x|)) =
        Real.exp (-(6 * q) * |x|) * Real.exp (q * B x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsec (x : ℝ) : Integrable (fun B : C(ℝ, ℝ) =>
      Real.exp (q * (B x - 6 * |x|))) BM := by
    simp_rw [he]
    exact (hb.integrable_exp_mul_eval_provider q x).1.const_mul _
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hsec, ?_⟩
  apply (integrable_const (1 : ℝ)).mono'
    hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp_rw [he]
  rw [integral_const_mul, (hb.integrable_exp_mul_eval_provider q x).2, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have hmul := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
  linarith only [hmul]

/-- The integrated exponential envelope is in `L¹²` for the
decay range `a > 6`. Weighted Jensen uses base rate `a - 6`, so the
Gaussian twelfth moment cancels inside the normalized mixture;
`SHE`, `lm:stat`, lane B repair 1. Spatial integrability is explicit. -/
theorem brownian_exponential_envelope_memLp_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (a : ℝ) (ha : 6 < a) :
    (∀ᵐ p : BrownianStartSample Ω ∂P.prod BM,
      Integrable (fun y => Real.exp (-a * |y|) * Real.exp (p.2 y))) ∧
    MemLp (fun p : BrownianStartSample Ω =>
      ∫ y, Real.exp (-a * |y|) * Real.exp (p.2 y)) 12 (P.prod BM) := by
  let w := fun y : ℝ => Real.exp (-(a - 6) * |y|)
  have hwi : Integrable w := integrable_exp_neg_mul_abs (sub_pos.mpr ha)
  have hwpos : 0 < ∫ y, w y := integral_exp_pos hwi
  let ρ := (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (w y))
  have hρ : ρ univ = ENNReal.ofReal (∫ y, w y) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun y => Real.exp_nonneg _)]
  have : IsFiniteMeasure ρ := ⟨by rw [hρ]; exact ENNReal.ofReal_lt_top⟩
  have : NeZero ρ := ⟨by
    intro hz
    have hzero : ρ univ = 0 := by rw [hz]; rfl
    rw [hρ] at hzero
    exact (ENNReal.ofReal_pos.mpr hwpos).ne' hzero⟩
  let ν := (ρ univ)⁻¹ • ρ
  have : IsProbabilityMeasure ν := inferInstance
  let F := fun v : C(ℝ, ℝ) × ℝ => Real.exp (v.1 v.2 - 6 * |v.2|)
  let Y := fun B : C(ℝ, ℝ) => ∫ y, F (B, y) ∂ν
  have hFi : Integrable F (BM.prod ν) := by
    simpa only [one_mul] using damped_brownian_exponential_integrable BM hBM ν 1 (by norm_num)
  have hFpow : Integrable (fun v => F v ^ (12 : ℝ)) (BM.prod ν) := by
    have he (v : C(ℝ, ℝ) × ℝ) : F v ^ (12 : ℝ) =
        Real.exp (12 * (v.1 v.2 - 6 * |v.2|)) := by
      dsimp only [F]
      rw [← Real.exp_mul, mul_comm]
    simpa only [he] using damped_brownian_exponential_integrable BM hBM ν 12 (by norm_num)
  have hYm : Measurable Y :=
    (by fun_prop : Measurable F).stronglyMeasurable.integral_prod_right'.measurable
  -- Jensen is applied only after both mixed spatial-sample integrals exist.
  have hYpow : Integrable (fun B => Y B ^ (12 : ℝ)) BM :=
    (integrable_rpow_mixture BM ν F Y hYm.aemeasurable 12 (Or.inr (by norm_num))
      (hFi.prod_right_ae.mono fun B hB => ⟨hB, integral_exp_pos hB, rfl⟩)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => Real.exp_pos _) hFpow).1
  have hYnonneg (B : C(ℝ, ℝ)) : 0 ≤ Y B := integral_nonneg fun _ => Real.exp_nonneg _
  have hYLp : MemLp Y 12 BM := by
    apply (integrable_norm_rpow_iff hYm.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (hYnonneg _)] using hYpow
  -- Undo the density and its normalization to recover the original spatial integral.
  have hwm : Measurable (fun y => ENNReal.ofReal (w y)) := by fun_prop
  have hscale (B : C(ℝ, ℝ)) : Y B = (ρ univ).toReal⁻¹ *
      ∫ y, Real.exp (-a * |y|) * Real.exp (B y) := by
    dsimp only [Y, ν]
    rw [integral_smul_measure, ENNReal.toReal_inv,
      integral_withDensity_eq_integral_toReal_smul hwm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [w, F]
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have htotal : (ρ univ).toReal ≠ 0 := by rw [hρ, ENNReal.toReal_ofReal hwpos.le]; exact hwpos.ne'
  have hrecover (B : C(ℝ, ℝ)) : (∫ y, Real.exp (-a * |y|) * Real.exp (B y)) =
      (ρ univ).toReal * Y B := by rw [hscale]; field_simp
  have hspace : ∀ᵐ B ∂BM, Integrable (fun y => Real.exp (-a * |y|) * Real.exp (B y)) := by
    filter_upwards [hFi.prod_right_ae] with B hB
    have hBrho : Integrable (fun y => F (B, y)) ρ :=
      (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ univ))
        (ENNReal.inv_ne_top.mpr (NeZero.ne (ρ univ)))).mp hB
    have hBw := (integrable_withDensity_iff_integrable_smul' hwm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hBrho
    convert hBw using 1
    funext y
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, w, F]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hELp : MemLp (fun B : C(ℝ, ℝ) =>
      ∫ y, Real.exp (-a * |y|) * Real.exp (B y)) 12 BM := by
    simp_rw [hrecover]
    exact hYLp.const_mul _
  exact ⟨Measure.quasiMeasurePreserving_snd.ae hspace,
    hELp.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := BM))⟩

/-- The heat-generator formula gives a pointwise linear-time drift
envelope with unchanged spatial decay; `SHE`, lane B repair 1. -/
theorem tested_heat_difference_bound
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|))
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (y : ℝ) :
    Integrable (fun x => φ x * GreensCDRP.heat t (x - y)) ∧
      |(∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y| ≤
        (A * Real.exp (a ^ 2 / 2)) * t * Real.exp (-a * |y|) := by
  obtain ⟨hi, _, _, heq⟩ := tested_heat_sub_eq_integral_second_deriv
    φ hreg a A ha hφ hφ₂ t ht ht1 y
  refine ⟨hi, ?_⟩
  have hb : ‖∫ h in 0..t, ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y)‖ ≤
      ((A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |y|)) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro h hh
    rw [uIoc_of_le ht.le] at hh
    exact (test_second_deriv_heat_decay_bound φ hreg a A ha hφ₂ h hh.1
      (hh.2.trans ht1) y).2
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht] at hb
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end KPZErgodicity.StationaryMean

namespace KPZErgodicity

/-- The literal deterministic term in the accepted tested-mass expansion
is in `L¹²`, with norm `O(t)` on `0 < t ≤ 1`, under the original product
probability; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_drift_memLp_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      let D := fun p : BrownianStartSample Ω => ∫ x, φ x *
        ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))
      (∀ᵐ p ∂μ, (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
        Integrable (fun x => φ x * ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x)))) ∧
      Integrable D μ ∧ MemLp D 12 μ ∧ eLpNorm D 12 μ ≤ ENNReal.ofReal (C * t) := by
  let μ := P.prod BM
  let E := fun p : BrownianStartSample Ω => ∫ y, Real.exp (-a * |y|) * Real.exp (p.2 y)
  let K := A * Real.exp (a ^ 2 / 2)
  obtain ⟨hspace, hE⟩ := StationaryMean.brownian_exponential_envelope_memLp_twelve P BM hBM a ha
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
  have hK : 0 ≤ K := mul_nonneg hA (Real.exp_nonneg _)
  have hn : 0 ≤ (eLpNorm E 12 μ).toReal := ENNReal.toReal_nonneg
  refine ⟨1 + K * (eLpNorm E 12 μ).toReal, by positivity, ?_⟩
  intro t ht ht1
  dsimp only
  let D := fun p : BrownianStartSample Ω => ∫ x, φ x *
    ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))
  obtain ⟨hDi, _, hpair⟩ := stationary_brownian_start_drift_eq_heat_difference
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ t ht
  obtain ⟨_, _, hexpansion⟩ := stationary_brownian_start_tested_mass_expansion
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  obtain ⟨_, _, _, _, _, _, _, _, hpath⟩ := hexpansion t ht
  have hspaceD : ∀ᵐ p ∂μ,
      (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
      Integrable (fun x => φ x * ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))) :=
    hpath.mono fun _ hp => ⟨hp.1, hp.2.2.2.2.1⟩
  -- The heat-generator bound is integrated against the same initial Brownian path.
  have hb : ∀ᵐ p ∂μ, ‖D p‖ ≤ (K * t) * E p := by
    filter_upwards [hspace, hpair] with p hp hpairp
    dsimp only [D]
    rw [hpairp.2.2.2.2]
    calc
      _ ≤ ∫ y, (K * t) * (Real.exp (-a * |y|) * Real.exp (p.2 y)) := by
        apply norm_integral_le_of_norm_le (hp.const_mul _) (ae_of_all _ fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_right
          (StationaryMean.tested_heat_difference_bound φ hreg a A
            (by linarith only [ha]) hφ hφ₂ t ht ht1 y).2 (Real.exp_nonneg _)).trans_eq (by ring)
      _ = (K * t) * E p := integral_const_mul _ _
  have hdom : MemLp (fun p => (K * t) * E p) 12 μ := hE.const_mul _
  have hD : MemLp D 12 μ := hdom.mono' hDi.aestronglyMeasurable hb
  have hnorm := eLpNorm_mono_ae_real (p := 12) hD.aestronglyMeasurable hb
  refine ⟨hspaceD, hDi, hD, hnorm.trans ?_⟩
  change eLpNorm ((K * t) • E) 12 μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (mul_nonneg hK ht.le)]
  conv_lhs => rw [← ENNReal.ofReal_toReal hE.eLpNorm_ne_top]
  rw [← ENNReal.ofReal_mul (mul_nonneg hK ht.le)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [ht, mul_nonneg hK hn]

end KPZErgodicity

namespace KPZErgodicity.StationaryMean

/-- The normalized pointwise heat increment tends to half the second
derivative, by the heat-generator identity and its endpoint limit;
`SHE`, lane B repair 1. -/
theorem tested_heat_difference_div_time_tendsto
    (φ : C(ℝ, ℝ)) (hreg : ContDiff ℝ 2 φ) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) (y : ℝ) :
    (∀ t : ℝ, 0 < t → Integrable (fun x => φ x * GreensCDRP.heat t (x - y))) ∧
    Tendsto (fun t : ℝ => ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) / t)
      (𝓝[>] 0) (𝓝 (deriv (deriv φ) y / 2)) := by
  let K := fun h : ℝ => ∫ x, deriv (deriv φ) x * GreensCDRP.heat h (x - y)
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  have hKm : Measurable K := by
    have hj : Measurable (fun v : ℝ × ℝ =>
        deriv (deriv φ) v.2 * GreensCDRP.heat v.1 (v.2 - y)) :=
      (hdreg.continuous_deriv_one.measurable.comp measurable_snd).mul
        (GreensCDRP.measurable_heat.comp
          (show Measurable (fun v : ℝ × ℝ => (v.1, v.2 - y)) from by fun_prop))
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  -- FTC at the right endpoint gives the limit of the time average.
  have hD : HasDerivWithinAt (fun u => ∫ h in 0..u, K h)
      (deriv (deriv φ) y) (Ioi 0) 0 :=
    (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (by simp : IntervalIntegrable K volume 0 0)
      (s := Ici 0) (t := Ioi 0) hKm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((test_second_deriv_heat_tendsto_zero φ hreg a A ha hφ₂ y).2.mono_left inf_le_left)).mono Ioi_subset_Ici_self
  have havg := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hD
  have hhalf : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * ((∫ h in 0..t, K h) / t))
      (𝓝[>] 0) (𝓝 (deriv (deriv φ) y / 2)) := by
    simpa only [slope, intervalIntegral.integral_same, vsub_eq_sub, sub_zero,
      smul_eq_mul, div_eq_mul_inv, mul_comm, one_mul] using havg.const_mul (1 / 2 : ℝ)
  refine ⟨fun t ht => integrable_tested_heat_kernel φ a A ha hφ t y ht, hhalf.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with t ht ht1
  rw [(tested_heat_sub_eq_integral_second_deriv φ hreg a A ha hφ hφ₂ t ht ht1 y).2.2.2]
  dsimp only [K]
  ring

end KPZErgodicity.StationaryMean

namespace KPZErgodicity

/-- The deterministic drift divided by `t X₀` converges in `L¹` of the
original product probability to the tested second derivative divided by
`2 X₀`; `SHE`, `lm:stat`, lane B repair 1. The sample majorant is integrable
by Cauchy–Schwarz using the exponential envelope and inverse initial mass. -/
theorem stationary_brownian_start_normalized_drift_tendsto_L1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
    (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
    let D := fun (t : ℝ) (p : BrownianStartSample Ω) => ∫ x, φ x *
      ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))
    let L := fun p : BrownianStartSample Ω =>
      (∫ x, deriv (deriv φ) x * Real.exp (p.2 x)) / (2 * X₀ p)
    (∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < X₀ p ∧
      Integrable (fun x => deriv (deriv φ) x * Real.exp (p.2 x))) ∧
    Integrable L μ ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      (∀ᵐ p ∂μ, (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
        Integrable (fun x => φ x * ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x)))) ∧
      Integrable (fun p => D t p / (t * X₀ p)) μ) ∧
    Tendsto (fun t : ℝ => ∫ p, |D t p / (t * X₀ p) - L p| ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let μ := P.prod BM
  let X₀ := fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)
  let R := fun p : BrownianStartSample Ω => (∫ x, deriv (deriv φ) x * Real.exp (p.2 x)) / 2
  let f := fun (t y : ℝ) => ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) / t
  let V := fun (t : ℝ) (p : BrownianStartSample Ω) => ∫ y, f t y * Real.exp (p.2 y)
  let E := fun p : BrownianStartSample Ω => ∫ y, Real.exp (-a * |y|) * Real.exp (p.2 y)
  let K := A * Real.exp (a ^ 2 / 2)
  have ha0 : 0 < a := by linarith only [ha]
  have hdreg : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hreg)).2.2
  have hmeas (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun p : BrownianStartSample Ω => ∫ y, g y * Real.exp (p.2 y)) := by
    have hj : Measurable (fun v : C(ℝ, ℝ) × ℝ => g v.2 * Real.exp (v.1 v.2)) :=
      (hg.comp measurable_snd).mul continuous_eval.measurable.exp
    exact hj.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_snd
  have hXm : Measurable X₀ := hmeas φ φ.continuous.measurable
  have hRm : Measurable R := (hmeas _ hdreg.continuous_deriv_one.measurable).div_const 2
  have hfm (t : ℝ) : Measurable (f t) := by
    have hj : Measurable (fun v : ℝ × ℝ => φ v.2 * GreensCDRP.heat t (v.2 - v.1)) :=
      (φ.continuous.measurable.comp measurable_snd).mul
        ((GreensCDRP.HeatKernel.continuous_heat_space t).measurable.comp (measurable_snd.sub measurable_fst))
    exact (hj.stronglyMeasurable.integral_prod_right'.measurable.sub φ.continuous.measurable).div_const t
  have hVm (t : ℝ) : Measurable (V t) := hmeas _ (hfm t)
  obtain ⟨hspace, hE⟩ := StationaryMean.brownian_exponential_envelope_memLp_twelve P BM hBM a ha
  obtain ⟨hdom, hinv⟩ := StationaryMean.brownian_initial_tested_mass_inverse_moment
    P BM hBM φ hφpos a A ha0 hφ 2 (by norm_num)
  -- Cauchy–Schwarz supplies the sample-level majorant on the original law.
  have hInv : MemLp (fun p => (X₀ p)⁻¹) 2 μ := by
    apply (memLp_two_iff_integrable_sq hXm.inv.aestronglyMeasurable).mpr
    simpa only [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, Pi.inv_apply, X₀, μ] using hinv
  have hbase : Integrable (fun p => E p * (X₀ p)⁻¹) μ :=
    (hE.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 12)).integrable_mul hInv
  have hfb (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (y : ℝ) :
      |f t y| ≤ K * Real.exp (-a * |y|) := by
    dsimp only [f]
    rw [abs_div, abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    exact (StationaryMean.tested_heat_difference_bound φ hreg a A ha0 hφ hφ₂ t ht ht1 y).2.trans_eq (by ring)
  have hRspace : ∀ᵐ p ∂μ, Integrable (fun y => deriv (deriv φ) y * Real.exp (p.2 y)) ∧
      |R p| ≤ (A / 2) * E p := by
    filter_upwards [hspace] with p hp
    have hb (y : ℝ) : ‖deriv (deriv φ) y * Real.exp (p.2 y)‖ ≤
        A * (Real.exp (-a * |y|) * Real.exp (p.2 y)) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hφ₂ y) (Real.exp_nonneg _)).trans_eq (by ring)
    refine ⟨(hp.const_mul A).mono' (by fun_prop) (ae_of_all _ hb), ?_⟩
    have hi := norm_integral_le_of_norm_le (hp.const_mul A) (ae_of_all _ hb)
    rw [integral_const_mul, Real.norm_eq_abs] at hi
    dsimp only [R]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right hi (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hVb (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : ∀ᵐ p ∂μ, |V t p| ≤ K * E p := by
    filter_upwards [hspace] with p hp
    have hi := norm_integral_le_of_norm_le (hp.const_mul K) (ae_of_all _ fun y => ?_)
      (f := fun y => f t y * Real.exp (p.2 y))
    · rw [integral_const_mul, Real.norm_eq_abs] at hi
      exact hi
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hfb t ht ht1 y) (Real.exp_nonneg _)).trans_eq (by ring)
  -- First pass to the limit in the spatial integrals, for each admissible sample.
  have hVlim : ∀ᵐ p ∂μ, Tendsto (fun t => V t p) (𝓝[>] 0) (𝓝 (R p)) := by
    filter_upwards [hspace] with p hp
    have hl := tendsto_integral_filter_of_dominated_convergence
      (fun y => K * (Real.exp (-a * |y|) * Real.exp (p.2 y)))
      (F := fun t y => f t y * Real.exp (p.2 y))
      (Eventually.of_forall fun t => ((hfm t).mul p.2.continuous.measurable.exp).aestronglyMeasurable)
      ?_ (hp.const_mul K) (ae_of_all _ fun y =>
        (StationaryMean.tested_heat_difference_div_time_tendsto φ hreg a A ha0 hφ hφ₂ y).2.mul_const _)
    · have heR : (∫ y, deriv (deriv φ) y / 2 * Real.exp (p.2 y)) = R p := by
        dsimp only [R]
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring
      rw [heR] at hl
      exact hl
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
      exact ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (hfb t ht ht1 y) (Real.exp_nonneg _)).trans_eq (by ring)
  have hLi : Integrable (fun p => R p * (X₀ p)⁻¹) μ := by
    apply (hbase.const_mul (A / 2)).mono' (hRm.mul hXm.inv).aestronglyMeasurable
    filter_upwards [hdom, hRspace] with p hp hRp
    change ‖R p * (X₀ p)⁻¹‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hp.2.le)]
    exact (mul_le_mul_of_nonneg_right hRp.2 (inv_nonneg.mpr hp.2.le)).trans_eq (by ring)
  -- The same spatial envelope times the inverse mass dominates the L¹ errors.
  have hgb (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : ∀ᵐ p ∂μ,
      ‖|V t p * (X₀ p)⁻¹ - R p * (X₀ p)⁻¹|‖ ≤
        (K + A / 2) * (E p * (X₀ p)⁻¹) := by
    filter_upwards [hdom, hRspace, hVb t ht ht1] with p hp hRp hVp
    rw [Real.norm_eq_abs, abs_abs, ← sub_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.2.le)]
    exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hVp hRp.2))
      (inv_nonneg.mpr hp.2.le)).trans_eq (by ring)
  have hsample := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ)) (fun p => (K + A / 2) * (E p * (X₀ p)⁻¹))
    (F := fun t p => |V t p * (X₀ p)⁻¹ - R p * (X₀ p)⁻¹|) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall fun t => (((hVm t).mul hXm.inv).sub (hRm.mul hXm.inv)).abs.aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1; exact hgb t ht ht1)
    (hbase.const_mul _) (hVlim.mono fun p hp => by simpa only [sub_self, abs_zero] using
      ((hp.mul_const ((X₀ p)⁻¹)).sub_const (R p * (X₀ p)⁻¹)).abs)
  -- Transfer from the heat pairing to the literal drift using the accepted Fubini identity.
  have heq (t : ℝ) (ht : 0 < t) :
      (fun p : BrownianStartSample Ω => (∫ x, φ x *
        ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))) / (t * X₀ p))
        =ᵐ[μ] (fun p => V t p * (X₀ p)⁻¹) := by
    filter_upwards [(stationary_brownian_start_drift_eq_heat_difference
      P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ t ht).2.2] with p hp
    rw [hp.2.2.2.2]
    dsimp only [V, f]
    have hi : (∫ y, ((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) / t * Real.exp (p.2 y)) =
        ∫ y, (((∫ x, φ x * GreensCDRP.heat t (x - y)) - φ y) * Real.exp (p.2 y)) / t := by
      apply integral_congr_ae; exact ae_of_all _ fun y => by ring
    rw [hi, integral_div]
    ring
  have hLeq (p : BrownianStartSample Ω) :
      (∫ x, deriv (deriv φ) x * Real.exp (p.2 x)) / (2 * X₀ p) = R p * (X₀ p)⁻¹ := by dsimp only [R]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hdom, hRspace] with p hp hRp; exact ⟨hp.1, hp.2, hRp.1⟩
  · change Integrable (fun p => (∫ x, deriv (deriv φ) x * Real.exp (p.2 x)) / (2 * X₀ p)) μ
    simpa only [hLeq] using hLi
  · intro t ht ht1
    obtain ⟨_, _, hD⟩ := stationary_brownian_start_drift_memLp_twelve
      P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
    obtain ⟨hsp, _, hLp, _⟩ := hD t ht ht1
    refine ⟨hsp, ?_⟩
    have hi := (hLp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 12)).integrable_mul hInv
    convert hi.div_const t using 1
    funext p; dsimp only [Pi.mul_apply]; ring
  · change Tendsto (fun t : ℝ => ∫ p : BrownianStartSample Ω,
      |(∫ x, φ x * ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))) /
        (t * X₀ p) - (∫ x, deriv (deriv φ) x * Real.exp (p.2 x)) / (2 * X₀ p)| ∂μ)
        (𝓝[>] 0) (𝓝 0)
    simp_rw [hLeq]
    simp only [integral_zero] at hsample
    apply hsample.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integral_congr_ae ((heq t ht).mono fun p hp => congrArg (fun q : ℝ => |q - R p * (X₀ p)⁻¹|) hp)).symm

end KPZErgodicity
