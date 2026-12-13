module

public import KPZErgodicity.Main.Green.StationaryMean
public import Mathlib.MeasureTheory.Function.UniformIntegrable

@[expose] public section

/-! # Expectation transfer for the stationary Brownian-start height

The unit increment law from `lm:stat` and the square moment from `SHE`
give uniform integrability on the original product probability space.
This is the expectation-passage step in lane B rate identification.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

/-- The normalized integer-time CDRP Brownian-start heights have L² norm
bounded by the one-time height norm; `lm:stat`, lane B rate identification.
Telescoping and Minkowski require no independence of the unit increments. -/
theorem stationary_brownian_start_normalized_height_L2_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (n : ℕ) :
    MemLp (fun p => Real.log (brownianStartValue 0 (U p) (n + 1)
      (by positivity) 0) / (n + 1 : ℝ)) 2 (P.prod BM) ∧
    eLpNorm (fun p => Real.log (brownianStartValue 0 (U p) (n + 1)
      (by positivity) 0) / (n + 1 : ℝ)) 2 (P.prod BM) ≤
      eLpNorm (fun p => Real.log (brownianStartValue 0 (U p) 1 (by norm_num) 0))
        2 (P.prod BM) := by
  classical
  let μ := P.prod BM
  let H (j : ℕ) (p : BrownianStartSample Ω) :=
    Real.log (brownianStartValue 0 (U p) j (Nat.cast_nonneg j) 0)
  let D (j : ℕ) := H (j + 1) - H j
  have hH (j : ℕ) : MemLp (H j) 2 μ :=
    (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU
      ⟨j, Nat.cast_nonneg j⟩ 0).2
  -- Pinning at zero is lifted by the original second projection.
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun B => B) 1 0 hBM).2
  have hzero : H 0 =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU, (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae hpin]
      with p hp hB
    simp only [H, Nat.cast_zero]
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (U p) hp 0, hB,
      mul_zero, add_zero]
  -- Each unit increment has the same L² norm as H₁.
  have hlaw (j : ℕ) : IdentDistrib (D j) (H 1) μ μ := by
    simpa only [D, H, Pi.sub_def, Nat.cast_add, Nat.cast_one] using
      stationary_brownian_start_height_increment_law P W hW Z hZ BM hBM U hU
        ⟨j, Nat.cast_nonneg j⟩ 1 (by norm_num)
  have htel : H (n + 1) =ᵐ[μ] ∑ j ∈ Finset.range (n + 1), D j := by
    filter_upwards [hzero] with p hp
    simp only [Finset.sum_apply, D, Pi.sub_apply]
    rw [Finset.sum_range_sub (fun j => H j p), hp, sub_zero]
  -- Minkowski bounds the telescoped sum, then normalization cancels its length.
  have hnorm : eLpNorm ((n + 1 : ℝ)⁻¹ • H (n + 1)) 2 μ ≤ eLpNorm (H 1) 2 μ := by
    rw [eLpNorm_congr_ae (htel.const_smul (n + 1 : ℝ)⁻¹), Finset.smul_sum]
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    simp_rw [eLpNorm_const_smul, fun j => (hlaw j).eLpNorm_eq 2, ← Finset.mul_sum]
    rw [enorm_inv (by positivity)]
    have hcast : ‖(n + 1 : ℝ)‖ₑ = (n + 1 : ℝ≥0∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.enorm_natCast (n + 1)
    rw [hcast, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul' ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, le_refl]
  have hmem := (hH (n + 1)).const_smul (n + 1 : ℝ)⁻¹
  simpa only [H, Nat.cast_add, Nat.cast_one, Pi.smul_def, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using And.intro hmem hnorm

private theorem unif_integrable_one_of_two
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hb : ∀ i, eLpNorm (f i) 2 μ ≤ C) : UnifIntegrable f 1 μ := by
  -- Hölder on restrictions gives the uniform modulus C * μ(s)^(1/2).
  have hmod : Tendsto (fun δ : ℝ≥0∞ => C * δ ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) :=
    ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (by norm_num)
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp hmod ε hε)
  refine ⟨δ, hδ, fun i s hs => ?_⟩
  have hr := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (μ := μ.restrict s) (by norm_num)
    ((hf i).mono_measure Measure.restrict_le_self)
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show (1 / (1 : ℝ) - 1 / 2) = 1 / 2 by norm_num] at hr
  rw [Measure.restrict_apply_univ] at hr
  exact hr.trans ((mul_le_mul'
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb i))
    (ENNReal.rpow_le_rpow hs (by norm_num))).trans (hδε (Set.mem_Iic.mpr le_rfl)))

/-- The normalized integer-time CDRP Brownian-start heights are uniformly
integrable at exponent one on the original product space; `lm:stat`,
lane B rate identification. The uniform L² bound supplies Hölder's modulus. -/
theorem stationary_brownian_start_normalized_height_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) :
    UniformIntegrable (fun (n : ℕ) p => Real.log (brownianStartValue 0 (U p)
      (n + 1) (by positivity) 0) / (n + 1 : ℝ)) 1 (P.prod BM) := by
  let μ := P.prod BM
  let F (n : ℕ) (p : BrownianStartSample Ω) :=
    Real.log (brownianStartValue 0 (U p) (n + 1) (by positivity) 0) / (n + 1 : ℝ)
  let C := eLpNorm (fun p => Real.log (brownianStartValue 0 (U p) 1 (by norm_num) 0)) 2 μ
  have hC : C ≠ ∞ :=
    (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU
      ⟨1, by norm_num⟩ 0).2.ne_top
  have hb (n : ℕ) : MemLp (F n) 2 μ ∧ eLpNorm (F n) 2 μ ≤ C :=
    stationary_brownian_start_normalized_height_L2_bound P W hW Z hZ BM hBM U hUm hU n
  refine ⟨unif_integrable_one_of_two μ F (fun n => (hb n).1.aestronglyMeasurable)
    C hC (fun n => (hb n).2), C.toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (hb n).2

/-- Almost-sure convergence of the normalized CDRP Brownian-start heights
to a real constant passes to L¹ and their expectations; `lm:stat`, lane B
rate identification. The shape proof supplies the convergence premise. -/
theorem stationary_brownian_start_normalized_height_expectation_transfer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (c : ℝ)
    (hc : ∀ᵐ p ∂P.prod BM, Tendsto (fun n : ℕ =>
      Real.log (brownianStartValue 0 (U p) (n + 1) (by positivity) 0) / (n + 1 : ℝ))
        atTop (𝓝 c)) :
    (∀ n : ℕ, Integrable (fun p => Real.log (brownianStartValue 0 (U p)
      (n + 1) (by positivity) 0) / (n + 1 : ℝ)) (P.prod BM)) ∧
    Tendsto (fun n : ℕ => eLpNorm (fun p =>
      Real.log (brownianStartValue 0 (U p) (n + 1) (by positivity) 0) / (n + 1 : ℝ) - c)
        1 (P.prod BM)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ p, Real.log (brownianStartValue 0 (U p)
      (n + 1) (by positivity) 0) / (n + 1 : ℝ) ∂P.prod BM) atTop (𝓝 c) := by
  let μ := P.prod BM
  let F (n : ℕ) (p : BrownianStartSample Ω) :=
    Real.log (brownianStartValue 0 (U p) (n + 1) (by positivity) 0) / (n + 1 : ℝ)
  have hui : UniformIntegrable F 1 μ :=
    stationary_brownian_start_normalized_height_uniformIntegrable P W hW Z hZ BM hBM U hUm hU
  have hFi (n : ℕ) : Integrable (F n) μ := (hui.memLp n).integrable le_rfl
  -- Uniform integrability upgrades the shape limit to L¹ on the same sample space.
  have hL1 : Tendsto (fun n => eLpNorm (F n - fun _ => c) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl (by norm_num)
      (fun n => hui.aestronglyMeasurable n) (memLp_const c) hui.unifIntegrable hc
  refine ⟨hFi, hL1, ?_⟩
  -- The integral-of-difference bound transfers L¹ convergence to expectations.
  have hdiff (n : ℕ) : edist (∫ p, F n p ∂μ) c ≤ eLpNorm (F n - fun _ => c) 1 μ := by
    calc
      edist (∫ p, F n p ∂μ) c = edist (∫ p, F n p ∂μ) (∫ _ : BrownianStartSample Ω, c ∂μ) := by
        rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫⁻ p, edist (F n p) c ∂μ :=
        edist_integral_le_lintegral_edist (hFi n) (integrable_const c)
      _ = eLpNorm (F n - fun _ => c) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_enorm
          ((hui.aestronglyMeasurable n).sub aestronglyMeasurable_const)]
        simp only [Pi.sub_apply, edist_eq_enorm_sub]
  exact tendsto_iff_edist_tendsto_0.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ => zero_le) hdiff)

end KPZErgodicity

end
