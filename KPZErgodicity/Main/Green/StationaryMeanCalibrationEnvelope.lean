module

public import KPZErgodicity.Main.Green.StationaryMeanAux
public import PathLaws.Brownian.DriftedLawsAux
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # A common Brownian envelope for stationary calibration

Source: `SHE`, lane B repair 2, and the stationary-mean part of the route B
referee report, §4. The neighborhood has radius `1/64` throughout.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity.StationaryMean

/-- The literal spatial exponential envelope is measurable in the path;
`SHE`, lane B repair 2. -/
theorem measurable_calibration_envelope
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν) := by
  have heval : Measurable (fun v : C(ℝ, ℝ) × ℝ => v.1 v.2) := continuous_eval.measurable
  have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ => Real.exp (|v.1 v.2| / 16)) := by
    simpa only [Real.norm_eq_abs] using (heval.norm.div_const 16).exp
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem exp_abs_le_sum (z : ℝ) :
    Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hz]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- The common envelope has a sixteenth moment, with its spatial domain
on a single conull event; `SHE`, lane B repair 2. -/
theorem brownian_calibration_envelope_memLp_sixteen
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => Real.exp (|x| / 2)) ν) :
    (∀ᵐ B ∂BM, Integrable (fun x => Real.exp (|B x| / 16)) ν) ∧
      MemLp (fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν) 16 BM := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  -- The two signed Gaussian moments dominate the absolute exponential.
  have hsec (x : ℝ) : Integrable (fun B : C(ℝ, ℝ) => Real.exp |B x|) BM := by
    have hp := (hb.integrable_exp_mul_eval_provider 1 x).1
    have hn := (hb.integrable_exp_mul_eval_provider (-1) x).1
    apply (hp.add hn).mono' (by
      simpa only [Real.norm_eq_abs] using
        ((continuous_eval_const x).measurable.norm.exp.aestronglyMeasurable :
          AEStronglyMeasurable (fun B : C(ℝ, ℝ) => Real.exp ‖B x‖) BM))
    filter_upwards [] with B
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, neg_one_mul,
      Pi.add_apply]
      using exp_abs_le_sum (B x)
  have hmean (x : ℝ) : (∫ B : C(ℝ, ℝ), Real.exp |B x| ∂BM) ≤
      2 * Real.exp (|x| / 2) := by
    have hp := hb.integrable_exp_mul_eval_provider 1 x
    have hn := hb.integrable_exp_mul_eval_provider (-1) x
    have hi := integral_mono (hsec x) (hp.1.add hn.1)
      (fun B => by simpa only [one_mul, neg_one_mul, Pi.add_apply] using exp_abs_le_sum (B x))
    simp only [Pi.add_apply] at hi
    rw [integral_add hp.1 hn.1, hp.2, hn.2] at hi
    norm_num only [one_pow, neg_one_sq, one_mul] at hi
    linarith only [hi]
  -- Tonelli/Fubini gives the sixteenth power of the spatial integrand.
  have hfull : Integrable (fun v : C(ℝ, ℝ) × ℝ => Real.exp |v.1 v.2|)
      (BM.prod ν) := by
    have hm : Measurable (fun v : C(ℝ, ℝ) × ℝ => Real.exp |v.1 v.2|) := by
      simpa only [Real.norm_eq_abs] using
        (continuous_eval : Continuous (fun v : C(ℝ, ℝ) × ℝ => v.1 v.2)).measurable.norm.exp
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hsec, ?_⟩
    apply (hν.const_mul 2).mono'
      hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [] with x
    simp only [Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ => Real.exp_nonneg _)]
    exact hmean x
  have hFi : Integrable (fun v : C(ℝ, ℝ) × ℝ => Real.exp (|v.1 v.2| / 16))
      (BM.prod ν) := by
    have heval : Measurable (fun v : C(ℝ, ℝ) × ℝ => v.1 v.2) := continuous_eval.measurable
    apply hfull.mono' (by
      simpa only [Real.norm_eq_abs] using
        ((heval.norm.div_const 16).exp.aestronglyMeasurable :
            AEStronglyMeasurable (fun v : C(ℝ, ℝ) × ℝ =>
              Real.exp (‖v.1 v.2‖ / 16)) (BM.prod ν)))
    filter_upwards [] with v
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    linarith only [abs_nonneg (v.1 v.2)]
  have hFpow : Integrable (fun v : C(ℝ, ℝ) × ℝ =>
      Real.exp (|v.1 v.2| / 16) ^ (16 : ℝ)) (BM.prod ν) := by
    have he (v : C(ℝ, ℝ) × ℝ) :
        Real.exp (|v.1 v.2| / 16) ^ (16 : ℝ) = Real.exp |v.1 v.2| := by
      rw [← Real.exp_mul]
      congr 1
      ring
    simpa only [he] using hfull
  -- Probability Jensen converts the mixed power to a moment of the integral.
  have hm := measurable_calibration_envelope ν
  have hp := (integrable_rpow_mixture BM ν
    (fun v => Real.exp (|v.1 v.2| / 16))
    (fun B => ∫ x, Real.exp (|B x| / 16) ∂ν) hm.aemeasurable
    16 (Or.inr (by norm_num))
    (hFi.prod_right_ae.mono fun B hB => ⟨hB, integral_exp_pos hB, rfl⟩)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => Real.exp_pos _) hFpow).1
  refine ⟨hFi.prod_right_ae, ?_⟩
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa only [ENNReal.toReal_ofNat,
    Real.norm_of_nonneg (integral_nonneg fun _ => Real.exp_nonneg _)] using hp

private theorem calibration_integrand_bound
    (z c r : ℝ) (k : ℕ) (hc : 0 < c) (hc₂ : c ≤ 2)
    (hr : |r| ≤ 1 / 64) (hk : k ≤ 5) :
    ‖(c * z) ^ k * Real.exp (r * c * z)‖ ≤
      ((64 : ℝ) ^ 5 * 120) * Real.exp (|z| / 16) := by
  have hrc : |r * c| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hc]
    calc
      |r| * c ≤ (1 / 64) * 2 := mul_le_mul hr hc₂ hc.le (by norm_num)
      _ = _ := by norm_num
  have hexp : r * c * z ≤ |z| / 32 := by
    calc
      r * c * z ≤ |r * c * z| := le_abs_self _
      _ = |r * c| * |z| := abs_mul _ _
      _ ≤ (1 / 32) * |z| := mul_le_mul_of_nonneg_right hrc (abs_nonneg _)
      _ = _ := by ring
  -- The kth term of the exponential series absorbs each polynomial.
  have hseries := Real.pow_div_factorial_le_exp (|z| / 32)
    (div_nonneg (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 32)) k
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpoly : (2 * |z|) ^ k ≤
      ((64 : ℝ) ^ k * (k.factorial : ℝ)) * Real.exp (|z| / 32) := by
    have hs := (div_le_iff₀ hfact).mp hseries
    calc
      (2 * |z|) ^ k = (64 : ℝ) ^ k * (|z| / 32) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ (64 : ℝ) ^ k * (Real.exp (|z| / 32) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hcoef : (64 : ℝ) ^ k * (k.factorial : ℝ) ≤ (64 : ℝ) ^ 5 * 120 := by
    interval_cases k <;> norm_num
  rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hc,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    (c * |z|) ^ k * Real.exp (r * c * z) ≤
        (2 * |z|) ^ k * Real.exp (|z| / 32) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hc.le (abs_nonneg z))
        (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg z)) k)
        (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
    _ ≤ (((64 : ℝ) ^ k * (k.factorial : ℝ)) * Real.exp (|z| / 32)) *
        Real.exp (|z| / 32) := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = ((64 : ℝ) ^ k * (k.factorial : ℝ)) * Real.exp (|z| / 16) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)

private theorem calibration_spatial_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : C(ℝ, ℝ))
    (hB : Integrable (fun x => Real.exp (|B x| / 16)) ν)
    (c r : ℝ) (k : ℕ) (hc : 0 < c) (hc₂ : c ≤ 2)
    (hr : |r| ≤ 1 / 64) (hk : k ≤ 5) :
    Integrable (fun x => (c * B x) ^ k * Real.exp (r * c * B x)) ν ∧
      |∫ x, (c * B x) ^ k * Real.exp (r * c * B x) ∂ν| ≤
        ((64 : ℝ) ^ 5 * 120) * (∫ x, Real.exp (|B x| / 16) ∂ν) := by
  have hdom := hB.const_mul ((64 : ℝ) ^ 5 * 120)
  have hbound := ae_of_all ν fun x => calibration_integrand_bound (B x) c r k hc hc₂ hr hk
  refine ⟨hdom.mono' (by fun_prop) hbound, ?_⟩
  have hi := norm_integral_le_of_norm_le hdom hbound
  rw [Real.norm_eq_abs, integral_const_mul] at hi
  exact hi

private theorem calibration_spatial_derivative
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : C(ℝ, ℝ))
    (hB : Integrable (fun x => Real.exp (|B x| / 16)) ν)
    (c r : ℝ) (k : ℕ) (hc : 0 < c) (hc₂ : c ≤ 2)
    (hr : |r| < 1 / 64) (hk : k ≤ 4) :
    HasDerivAt (fun s => ∫ x, (c * B x) ^ k * Real.exp (s * c * B x) ∂ν)
      (∫ x, (c * B x) ^ (k + 1) * Real.exp (r * c * B x) ∂ν) r := by
  -- Differentiate on one open interval, using the same spatial majorant.
  have hdiff (x s : ℝ) :
      HasDerivAt (fun t => (c * B x) ^ k * Real.exp (t * c * B x))
        ((c * B x) ^ (k + 1) * Real.exp (s * c * B x)) s := by
    convert ((((hasDerivAt_id s).mul_const c).mul_const (B x)).exp.const_mul
      ((c * B x) ^ k)) using 1 <;> dsimp only [id_eq]
    ring
  have hnhds : Ioo (-(1 / 64 : ℝ)) (1 / 64) ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds (abs_lt.mp hr)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall fun _ => by fun_prop)
    (calibration_spatial_bound ν B hB c r k hc hc₂ hr.le (by omega)).1
    (by fun_prop)
    (ae_of_all _ fun x s hs => calibration_integrand_bound (B x) c s (k + 1)
      hc hc₂ (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (by omega))
    (hB.const_mul ((64 : ℝ) ^ 5 * 120))
    (ae_of_all _ fun x s _ => hdiff x s)).2

private theorem calibration_spatial_inverse
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : C(ℝ, ℝ))
    (hB : Integrable (fun x => Real.exp (|B x| / 16)) ν)
    (c r : ℝ) (hc : 0 < c) (hc₂ : c ≤ 2) (hr : |r| ≤ 1 / 64) :
    0 < (∫ x, (c * B x) ^ (0 : ℕ) * Real.exp (r * c * B x) ∂ν) ∧
      (∫ x, (c * B x) ^ (0 : ℕ) * Real.exp (r * c * B x) ∂ν)⁻¹ ≤
        ∫ x, Real.exp (|B x| / 16) ∂ν := by
  have hi : Integrable (fun x => Real.exp (r * c * B x)) ν := by
    simpa only [pow_zero, one_mul] using
      (calibration_spatial_bound ν B hB c r 0 hc hc₂ hr (by omega)).1
  have hminus : Integrable (fun x => Real.exp (-(r * c * B x))) ν := by
    have ht := (calibration_spatial_bound ν B hB c (-r) 0 hc hc₂
      (by simpa only [abs_neg] using hr) (by omega)).1
    simpa only [pow_zero, one_mul, neg_mul] using ht
  have hpos := integral_exp_pos hi
  -- Direct inverse Jensen keeps the actual positive denominator.
  have hj := integral_rpow_le_of_sign ν (fun x => Real.exp (r * c * B x))
    (-1) (Or.inl (by norm_num)) hi
    (ae_of_all _ fun _ => Real.exp_pos _) hpos
    (by simpa only [Real.rpow_neg_one, Real.exp_neg] using hminus)
  simp only [Real.rpow_neg_one, ← Real.exp_neg] at hj
  simp only [pow_zero, one_mul]
  refine ⟨hpos, hj.trans (integral_mono hminus hB fun x => ?_)⟩
  apply Real.exp_le_exp.mpr
  have hrc : |r * c| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hc]
    calc
      |r| * c ≤ (1 / 64) * 2 := mul_le_mul hr hc₂ hc.le (by norm_num)
      _ = _ := by norm_num
  calc
    -(r * c * B x) ≤ |r * c * B x| := neg_le_abs _
    _ = |r * c| * |B x| := abs_mul _ _
    _ ≤ (1 / 32) * |B x| := mul_le_mul_of_nonneg_right hrc (abs_nonneg _)
    _ ≤ |B x| / 16 := by linarith only [abs_nonneg (B x)]

/-- A single `L¹⁶` Brownian envelope controls the literal calibration
integrals, their spatial derivatives, and the reciprocal of the same
positive mass on radius `1/64`; `SHE`, lane B repair 2. The event precedes
all scale, parameter and derivative-order quantifiers. -/
theorem brownian_calibration_fixed_radius
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => Real.exp (|x| / 2)) ν) :
    Measurable (fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν) ∧
    MemLp (fun B : C(ℝ, ℝ) => ∫ x, Real.exp (|B x| / 16) ∂ν) 16 BM ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ B ∂BM,
      Integrable (fun x => Real.exp (|B x| / 16)) ν ∧
      ∀ c : ℝ, 0 < c → c ≤ 2 →
        (∀ r : ℝ, |r| ≤ 1 / 64 →
          (∀ k : ℕ, k ≤ 5 →
            Integrable (fun x => (c * B x) ^ k * Real.exp (r * c * B x)) ν ∧
            |∫ x, (c * B x) ^ k * Real.exp (r * c * B x) ∂ν| ≤
              C * (∫ x, Real.exp (|B x| / 16) ∂ν)) ∧
          0 < (∫ x, (c * B x) ^ (0 : ℕ) * Real.exp (r * c * B x) ∂ν) ∧
          (∫ x, (c * B x) ^ (0 : ℕ) * Real.exp (r * c * B x) ∂ν)⁻¹ ≤
            ∫ x, Real.exp (|B x| / 16) ∂ν) ∧
        (∀ r : ℝ, |r| < 1 / 64 → ∀ k : ℕ, k ≤ 4 →
          HasDerivAt (fun s => ∫ x, (c * B x) ^ k * Real.exp (s * c * B x) ∂ν)
            (∫ x, (c * B x) ^ (k + 1) * Real.exp (r * c * B x) ∂ν) r) := by
  obtain ⟨hspace, hLp⟩ := brownian_calibration_envelope_memLp_sixteen BM hBM ν hν
  refine ⟨measurable_calibration_envelope ν, hLp, (64 : ℝ) ^ 5 * 120, by positivity, ?_⟩
  filter_upwards [hspace] with B hB
  refine ⟨hB, fun c hc hc₂ => ⟨fun r hr => ⟨fun k hk => ?_, ?_⟩,
    fun r hr k hk => calibration_spatial_derivative ν B hB c r k hc hc₂ hr hk⟩⟩
  · exact calibration_spatial_bound ν B hB c r k hc hc₂ hr hk
  · exact calibration_spatial_inverse ν B hB c r hc hc₂ hr

/-- The two spatial probabilities used for `A` and `C` share an `L¹⁶`
envelope `1 + Z₁ + Z₂`, with both spatial domains retained;
`SHE`, lane B repair 2. -/
theorem brownian_calibration_common_envelope_memLp_sixteen
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : Integrable (fun x => Real.exp (|x| / 2)) ν₁)
    (hν₂ : Integrable (fun x => Real.exp (|x| / 2)) ν₂) :
    (∀ᵐ B ∂BM, Integrable (fun x => Real.exp (|B x| / 16)) ν₁ ∧
      Integrable (fun x => Real.exp (|B x| / 16)) ν₂) ∧
    MemLp (fun B : C(ℝ, ℝ) => 1 + (∫ x, Real.exp (|B x| / 16) ∂ν₁) +
      (∫ x, Real.exp (|B x| / 16) ∂ν₂)) 16 BM := by
  obtain ⟨hs₁, hLp₁⟩ := brownian_calibration_envelope_memLp_sixteen BM hBM ν₁ hν₁
  obtain ⟨hs₂, hLp₂⟩ := brownian_calibration_envelope_memLp_sixteen BM hBM ν₂ hν₂
  exact ⟨hs₁.and hs₂, ((memLp_const (1 : ℝ)).add hLp₁).add hLp₂⟩

end KPZErgodicity.StationaryMean

end
