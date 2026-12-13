module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationCuspLimit
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationScaling
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationReciprocal
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KPZErgodicity

private theorem calibration_mean_remainder_bound
    (v R C K_R K_C r : ℝ) (hr : 0 < r)
    (hv : v = (1 - R) / (2 * r ^ 4) - C / (8 * r ^ 2))
    (hR : |R - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)| ≤ K_R * r ^ 5)
    (hC : |C - (1 + (1 / 12) * r ^ 2)| ≤ K_C * r ^ 3) :
    |v + 1 / 24| ≤ (K_R / 2 + K_C / 8) * r := by
  -- Subtract the literal Taylor polynomials: the inverse-square terms cancel.
  have he : v + 1 / 24 =
      -(R - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)) / (2 * r ^ 4) -
        (C - (1 + (1 / 12) * r ^ 2)) / (8 * r ^ 2) := by
    rw [hv]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |-(R - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)) / (2 * r ^ 4)| +
        |(C - (1 + (1 / 12) * r ^ 2)) / (8 * r ^ 2)| := abs_sub _ _
    _ = |R - (1 - (1 / 4) * r ^ 2 + (1 / 16) * r ^ 4)| / (2 * r ^ 4) +
        |C - (1 + (1 / 12) * r ^ 2)| / (8 * r ^ 2) := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * r ^ 4),
        abs_div, abs_of_pos (by positivity : 0 < 8 * r ^ 2)]
    _ ≤ (K_R * r ^ 5) / (2 * r ^ 4) + (K_C * r ^ 3) / (8 * r ^ 2) :=
      add_le_add (div_le_div_of_nonneg_right hR (by positivity))
        (div_le_div_of_nonneg_right hC (by positivity))
    _ = _ := by
      field_simp

/-- The SHE started independently from pinned variance-one two-sided Brownian
motion has one measurable physical solution whose integrable height at zero
has mean minus t/24; `SHE`, `NEind`, `f-la`, `def:bS`, lane B route. -/
theorem stationary_brownian_mean_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ U : BrownianStartSample Ω → BrownianStartSolution,
      Measurable U ∧
      (∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) ∧
      ∀ t : Set.Ici (0 : ℝ),
        Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 0)) (P.prod BM) ∧
        (∫ p, Real.log (brownianStartValue 0 (U p) t t.2 0) ∂P.prod BM) = -t.1 / 24 := by
  -- Choose the single physical solution before any cutoff or time.
  obtain ⟨U, hUm, hU, _⟩ :=
    exists_measurable_stationary_brownian_start P W hW Z hZ BM hBM
  refine ⟨U, hUm, hU, ?_⟩
  let t₁ : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
  let v := ∫ p, Real.log (brownianStartValue 0 (U p) t₁ t₁.2 0) ∂P.prod BM
  -- At time one, every admissible cusp coefficient is the same finite mean.
  have hcoefficient (a : ℝ) (ha : 6 < a) :
      v = a ^ 2 / 2 - a *
        (∫ B, (∫ x, Real.exp (-a * |x|) * Real.exp (B x))⁻¹ ∂BM) -
        (1 / 2) * ∫ B, (∫ x, Real.exp (-2 * a * |x|) * Real.exp (2 * B x)) /
          (∫ x, Real.exp (-a * |x|) * Real.exp (B x)) ^ 2 ∂BM := by
    have hmean := (stationary_brownian_start_mean_eq_calibration_cusp
      P W hW Z hZ BM hBM U hUm hU a ha).2.2.2 t₁
    simpa only [t₁, one_mul] using hmean.2
  -- Both expansions are on the original Brownian probability law.
  obtain ⟨_, K_R, _, hR⟩ :=
    StationaryMean.brownian_calibration_expected_reciprocal_expansion BM hBM
  obtain ⟨_, K_C, _, hC⟩ :=
    StationaryMean.brownian_calibration_expected_ratio_expansion BM hBM
  have hbound (r : ℝ) (hr : 0 < r) (hrle : r ≤ 1 / 128) :
      |v + 1 / 24| ≤ (K_R / 2 + K_C / 8) * r := by
    let a := (1 / r) ^ 2
    have hlarge : 128 ≤ 1 / r := (le_div_iff₀ hr).mpr (by linarith only [hrle])
    have ha : 6 < a := by dsimp only [a]; nlinarith only [hlarge]
    have hasqrt : (Real.sqrt a)⁻¹ = r := by
      dsimp only [a]
      rw [Real.sqrt_sq (by positivity : 0 ≤ 1 / r), one_div, inv_inv]
    have hrabs : |r| ≤ 1 / 128 := by rwa [abs_of_pos hr]
    obtain ⟨hRi, hRe⟩ := hR r hrabs
    obtain ⟨hCi, hCe⟩ := hC r hrabs
    have hscale := StationaryMean.brownian_calibration_expectation_scaling
      BM hBM a (by linarith only [ha])
    dsimp only at hscale
    rw [hasqrt] at hscale
    simp only [mul_comm 2 r] at hscale
    have hv : v =
        (1 - (∫ B, (∫ x, StationaryMean.calibrationDensity 1 x *
          Real.exp (r * B x))⁻¹ ∂BM)) / (2 * r ^ 4) -
        (∫ B, (∫ x, StationaryMean.calibrationDensity 2 x * Real.exp (r * 2 * B x)) /
          (∫ x, StationaryMean.calibrationDensity 1 x * Real.exp (r * B x)) ^ 2 ∂BM) /
          (8 * r ^ 2) := by
      rw [hcoefficient a ha, hscale.2.2.1 hRi, hscale.2.2.2 hCi]
      dsimp only [a]
      field_simp
      ring
    rw [abs_of_pos hr] at hRe hCe
    exact calibration_mean_remainder_bound v _ _ K_R K_C r hr hv hRe hCe
  -- Only the combined remainder tends to zero along the positive radii.
  have hradius : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 128)) atTop (𝓝 0) := by
    have ht := (tendsto_add_atTop_iff_nat 127).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc,
      show (127 : ℝ) + 1 = 128 by norm_num] using ht
  have hzero : |v + 1 / 24| ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => (K_R / 2 + K_C / 8) *
        (1 / ((n : ℝ) + 128))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hradius.const_mul (K_R / 2 + K_C / 8)
    apply ge_of_tendsto' ht
    intro n
    exact hbound (1 / ((n : ℝ) + 128)) (by positivity)
      ((div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 128)
        (by norm_num : (0 : ℝ) < 128)).mpr (by
          simp only [one_mul]
          exact le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hv : v = -1 / 24 := by
    have he := abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
    linarith only [he]
  -- A single fixed cusp supplies integrability and the mean at every time, including zero.
  have hfixed := (stationary_brownian_start_mean_eq_calibration_cusp
    P W hW Z hZ BM hBM U hUm hU 7 (by norm_num)).2.2.2
  intro t
  refine ⟨(hfixed t).1, ?_⟩
  rw [(hfixed t).2, ← hcoefficient 7 (by norm_num), hv]
  ring

end KPZErgodicity

end
