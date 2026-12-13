module

public import KPZHorizon.Zhang.BurkeSteinAux
public import KPZHorizon.Zhang.FirstJumpTail
public import PathLaws.Probability.ScalarLaws

@[expose] public section

/-!
# Auxiliary estimates for the corner Gamma identity

The logarithmic pullback and bounded test factors in Z,
`eq:corner-vertices` and `eq:global-Gamma-Stein`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open GaussianAnalysis.OneJumpLocalization
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang.GAMMA

/-- Pairing with level-zero white noise vanishes for an upper vertex and
gives the two-primitive difference for a lower vertex; Z,
`eq:white-noise-kernel`. -/
theorem energy_noise_pairing (φ : RealMollifier) (ε : PositiveReal)
    (x y t : ℝ) (k : Fin 2) :
    inner ℝ (energyTest φ ε y k t) (PiLp.single 2 0 (φ.slopeTest ε x)) =
      if k = 0 then psi φ ε (y + t - x) - psi φ ε (y - x) else 0 := by
  have hp (a : ℝ) : inner ℝ (φ.intervalTest ε a) (φ.slopeTest ε x) =
      psi φ ε (a - x) + psi φ ε x := by
    rw [real_inner_comm, psi_eq_covariancePrimitive_provider]
    exact ((φ.slope_interval_contraction_provider ε x a).2.2.1).trans (add_comm _ _)
  by_cases hk : k = 0
  · simp only [energyTest, hk, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.single_eq_same,
      PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
      PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero,
      inner_zero_right, inner_sub_left, hp]
    ring
  · simp only [energyTest, hk, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.single_eq_same,
      PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
      PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
      inner_zero_right, inner_zero_left, add_zero]

/-- The terminal cutoff may be removed in any bounded measurable quenched
test before the white-noise expectation is taken; Z, `eq:white-noise-expansion`.
The integrability clauses guard both endpoint integrals. -/
theorem cutoff_bounded_integral_limit {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (a : Icc (-(A : ℝ)) A)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ t, |f t| ≤ B) :
    (∀ L, Integrable f (smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)) ∧
    Integrable f (Q M.val ⟨ε.val, ε.property.le⟩ a 0) ∧
    Tendsto (fun L => ∫ t, f t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)
      (Filter.comap Subtype.val atTop)
      (𝓝 (∫ t, f t ∂Q M.val ⟨ε.val, ε.property.le⟩ a 0)) := by
  let cut := fun L => scaledSmoothCutoff M ε A χ hχ L
  have hcut (L : CutoffScale A) : IsProbabilityMeasure (smoothQ (cut L) a) :=
    (smoothQ_probability_provider _ _).2.2.2.1
  have hi (L : CutoffScale A) : Integrable f (smoothQ (cut L) a) := by
    have := hcut L
    exact (integrable_const B).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hb t)
  have hu := integral_Q_eq_density M.val ⟨ε.val, ε.property.le⟩ a 0 f hf B hb
  have he (L : CutoffScale A) : (∫ t, f t ∂smoothQ (cut L) a) =
      ∫ t, f t * smoothDensity (cut L) a t ∂reference β 0 := by
    change (∫ t, f t ∂(reference β 0).withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (smoothDensity_probability (cut L) a).2.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change (ENNReal.ofReal (smoothDensity (cut L) a t)).toReal * f t = _
      rw [ENNReal.toReal_ofReal ((smoothDensity_probability (cut L) a).1 t)]
      exact mul_comm _ _
  have hbound (L : CutoffScale A) := integral_density_change_bound (reference β 0)
    (smoothDensity (cut L) a) (density M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β))
    f (smoothDensity_probability (cut L) a).2.1
    (endpoint_is_probability_density M.val ⟨ε.val, ε.property.le⟩ a 0).2.1
    hf.aestronglyMeasurable B (Eventually.of_forall hb)
  have ht := (smooth_tv_convergence_provider (realMollifier_is_mollifier φ) ε A χ hχ
    (fun M L => scaledSmoothCutoff M ε A χ hχ L) (fun _ _ => rfl) M a).2
  refine ⟨hi, hu.1, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_)
    (by simpa only [mul_zero] using ht.const_mul B)
  rw [Real.norm_eq_abs, he L, hu.2.2]
  exact (hbound L).2.2.2

/-- Each white-noise kernel has absolute value at most one, independently of
the endpoint cutoff; Z, `eq:white-noise-kernel`. -/
theorem noise_pairing_bound (φ : RealMollifier) (ε : PositiveReal)
    (q : Measure ℝ) [IsProbabilityMeasure q] (x y : ℝ) :
    Integrable (fun t => psi φ ε (y + t - x) - psi φ ε (y - x)) q ∧
      |∫ t, psi φ ε (y + t - x) - psi φ ε (y - x) ∂q| ≤ 1 := by
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have hm : AEStronglyMeasurable
      (fun t => psi φ ε (y + t - x) - psi φ ε (y - x)) q :=
    ((hc.comp ((continuous_const.add continuous_id).sub continuous_const)).sub continuous_const).aestronglyMeasurable
  have hb (t : ℝ) : |psi φ ε (y + t - x) - psi φ ε (y - x)| ≤ 1 := by
    have hp := (psi_properties_provider φ ε).2.2.2.2.2.1
    exact (abs_sub _ _).trans (by linarith only [hp (y + t - x), hp (y - x)])
  refine ⟨(integrable_const (1 : ℝ)).mono' hm
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hb t), ?_⟩
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := q)
      (f := fun t => psi φ ε (y + t - x) - psi φ ε (y - x))
      (C := (1 : ℝ)) (Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using hb t)

/-- Gaussian duality with a fixed level-zero noise test, after removal of
the common terminal cutoff; Z, `eq:white-noise-expansion`.
This is a bounded-gradient test identity, before the corner contraction. -/
theorem noise_test_identity {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) {n : ℕ} (y : Fin n → Icc (-(A : ℝ)) A) (k : Fin n → Fin 2)
    (test : BoundedGradientTest n) (x : ℝ) :
    (∀ (M : PolynomialModel β φ.toFun) j, Integrable (fun t => psi φ ε (y j + t - x) - psi φ ε (y j - x))
      (Q M.val ⟨ε.val, ε.property.le⟩ (y j) 0)) ∧
    Integrable (fun M => test.val (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩
      (fun j => y j) k) * W (PiLp.single 2 0 (φ.slopeTest ε x)) M) P ∧
    Integrable (fun M => ∑ j, testPartial test j
      (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun i => y i) k) *
      (if k j = 0 then ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
        ∂Q M.val ⟨ε.val, ε.property.le⟩ (y j) 0 else 0)) P ∧
    (∫ M, test.val (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun j => y j) k) *
      W (PiLp.single 2 0 (φ.slopeTest ε x)) M ∂P) =
      ∫ M, ∑ j, testPartial test j
        (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun i => y i) k) *
        (if k j = 0 then ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
          ∂Q M.val ⟨ε.val, ε.property.le⟩ (y j) 0 else 0) ∂P := by
  classical
  obtain ⟨χ, hχ⟩ := exists_cutoff_profile_provider
  let L : ℕ → CutoffScale A := fun r => ⟨(r : ℝ) + (A + 2), by
    have := Nat.cast_nonneg (α := ℝ) r
    linarith⟩
  have hL : Tendsto L atTop (Filter.comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop :
      Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop).atTop_add tendsto_const_nhds)
  let cut := fun r (M : PolynomialModel β φ.toFun) => scaledSmoothCutoff M ε A χ hχ (L r)
  let f := fun r j (M : PolynomialModel β φ.toFun) =>
    cutoffLevelFreeEnergy M ε A χ hχ (L r) (y j) (k j)
  let D := fun r j (M : PolynomialModel β φ.toFun) => if k j = 0 then
    ∫ t, energyTest φ ε (y j) 0 t ∂smoothQ (cut r M) (y j)
      else energyTest φ ε (y j) (k j) 0
  let v := fun (M : PolynomialModel β φ.toFun) =>
    freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun j => y j) k
  let h : OneLevelNoise := PiLp.single 2 0 (φ.slopeTest ε x)
  let J := fun (M : PolynomialModel β φ.toFun) j => if k j = 0 then
    ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
      ∂Q M.val ⟨ε.val, ε.property.le⟩ (y j) 0 else 0
  let R := fun M => ∑ j, testPartial test j (v M) * J M j
  have hder r := GaussianSobolev.chain_provider P W hW (f r) (D r)
    (fun j => (cutoff_level_free_energy_gradient P hB W hW ε hEnv A χ hχ (L r) (y j) (k j)).2) test
  have hid r := GaussianSobolev.gaussian_ibp_provider P W hW _ _ (hder r) h
  -- The cutoff gradients have the same bounded scalar contraction.
  have hinner r M j : inner ℝ (D r j M) h = if k j = 0 then
      ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
        ∂smoothQ (cut r M) (y j) else 0 := by
    dsimp only [D]
    split_ifs with hk
    · rw [real_inner_comm, ← integral_inner (energyTest_integrable_smoothQ _ _)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change inner ℝ h (energyTest φ ε (y j) 0 t) = _
        rw [real_inner_comm, energy_noise_pairing, ite_eq_left rfl]
    · exact (energy_noise_pairing φ ε x (y j) 0 (k j)).trans (ite_eq_right hk)
  have hgrad r M : inner ℝ (∑ j, testPartial test j (fun i => f r i M) • D r j M) h =
      ∑ j, testPartial test j (fun i => f r i M) * inner ℝ (D r j M) h := by
    simp only [sum_inner, real_inner_smul_left]
  have hf M j : Tendsto (fun r => f r j M) atTop (𝓝 (v M j)) := by
    by_cases hk : k j = 0
    · simpa only [f, cutoffLevelFreeEnergy, hk, ↓reduceIte, v, freeEnergyVector, Function.comp_def] using
        ((smooth_cutoff_convergence_provider (realMollifier_is_mollifier φ) ε A χ hχ
          (fun M L => scaledSmoothCutoff M ε A χ hχ L) (fun _ _ => rfl) M (y j)).2.2.1.comp hL)
    · have hk1 : k j = 1 := by omega
      simpa only [f, cutoffLevelFreeEnergy, v, freeEnergyVector, hk1,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        (terminal_level_provider M.val ⟨ε.val, ε.property.le⟩ (y j)).2.1] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
          environment M.val ⟨ε.val, ε.property.le⟩ 1 (y j)) atTop _)
  have hJ M j : Tendsto (fun r => inner ℝ (D r j M) h) atTop (𝓝 (J M j)) := by
    simp_rw [hinner]
    by_cases hk : k j = 0
    · simp only [hk, ↓reduceIte, J]
      have hc : Continuous (psi φ ε) := by
        rw [psi_eq_covariancePrimitive_provider]
        exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
      apply (cutoff_bounded_integral_limit M ε A χ hχ (y j) _
        ((hc.measurable.comp ((measurable_const.add measurable_id).sub_const x)).sub measurable_const)
        1 (fun t => by
          change |psi φ ε (y j + t - x) - psi φ ε (y j - x)| ≤ 1
          apply (abs_sub _ _).trans
          have hp := (psi_properties_provider φ ε).2.2.2.2.2.1
          linarith only [hp (y j + t - x), hp (y j - x)])).2.2.comp hL
    · simp only [hk, ↓reduceIte, J]
      exact tendsto_const_nhds
  obtain ⟨C, hC, hb⟩ := common_cutoff_test_bound (β := β) ε A χ hχ y k test
  have hpoly : MemLp (fun M : PolynomialModel β φ.toFun => C * (1 + envelope M) ^ 4) 2 P := by
    have ht := (polynomial_exponential_envelope_memLp_two P hB 4 0 le_rfl).const_mul C
    simpa only [zero_mul, Real.exp_zero, mul_one] using ht
  have hWh := (hW.2.1.hasGaussianLaw_eval h).memLp_two
  have hdom : Integrable (fun M => C * (1 + envelope M) ^ 4 * |W h M|) P :=
    hpoly.integrable_mul hWh.norm
  have hleft M : Tendsto (fun r => test.val (fun j => f r j M) * W h M) atTop
      (𝓝 (test.val (v M) * W h M)) :=
    (test.property.1.continuous.tendsto _ |>.comp (tendsto_pi_nhds.mpr (hf M))).mul_const _
  have hleftbound r M : ‖test.val (fun j => f r j M) * W h M‖ ≤
      C * (1 + envelope M) ^ 4 * |W h M| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb (L r) M) (abs_nonneg _)
  have hl := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun r => (hid r).1.aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall (hleftbound r)) hdom
    (Eventually.of_forall hleft)
  obtain ⟨B, hB0, hparts⟩ := (testPartial_regular_bound test).2
  have hDb r M j : |inner ℝ (D r j M) h| ≤ 1 := by
    rw [hinner]
    split_ifs
    · have : IsProbabilityMeasure (smoothQ (cut r M) (y j)) :=
        (smoothQ_probability_provider _ _).2.2.2.1
      exact (noise_pairing_bound φ ε _ x (y j)).2
    · norm_num
  have hright M : Tendsto (fun r => inner ℝ
      (∑ j, testPartial test j (fun i => f r i M) • D r j M) h) atTop (𝓝 (R M)) := by
    simp_rw [hgrad]
    exact tendsto_finsetSum _ fun j _ =>
      ((testPartial_regular_bound test).1 j |>.tendsto _ |>.comp
        (tendsto_pi_nhds.mpr (hf M))).mul (hJ M j)
  have hrightbound r M : ‖inner ℝ
      (∑ j, testPartial test j (fun i => f r i M) • D r j M) h‖ ≤ n * B := by
    rw [hgrad, Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact (mul_le_mul (hparts j _) (hDb r M j) (abs_nonneg _) hB0).trans_eq (mul_one B)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hr := tendsto_integral_filter_of_dominated_convergence (fun _ => n * B)
    (Eventually.of_forall fun r => (hid r).2.1.aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall (hrightbound r))
    (integrable_const _) (Eventually.of_forall hright)
  have hiLeft : Integrable (fun M => test.val (v M) * W h M) P :=
    hdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun r => (hid r).1.aestronglyMeasurable) (Eventually.of_forall hleft))
      (Eventually.of_forall fun M => le_of_tendsto (hleft M).norm
        (Eventually.of_forall fun r => hleftbound r M))
  have hiRight : Integrable R P := (integrable_const (n * B)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun r => (hid r).2.1.aestronglyMeasurable) (Eventually.of_forall hright))
    (Eventually.of_forall fun M => le_of_tendsto (hright M).norm
      (Eventually.of_forall fun r => hrightbound r M))
  refine ⟨fun M j => ?_, hiLeft, hiRight, tendsto_nhds_unique hl ?_⟩
  · have : IsProbabilityMeasure (Q M.val ⟨ε.val, ε.property.le⟩ (y j) 0) :=
      (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
    exact (noise_pairing_bound φ ε _ x (y j)).1
  · exact hr.congr' (Eventually.of_forall fun r => (hid r).2.2.symm)

/-- The first-jump derivative retains the lower boundary term; Z,
`eq:first-jump-derivative`. -/
theorem first_jump_derivative {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (x : ℝ) :
    deriv (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0) x + noise M.val ε 0 x =
      1 - G M.val ⟨ε.val, ε.property.le⟩ x / β.val := by
  -- Differentiate the absolute-coordinate tail and its logarithm.
  rw [(first_jump_free_energy_hasDerivAt M.val ε x).deriv]
  ring

/-- The entrance coefficients at the lowest corner have the three source
values, with the even half-weight at the lower corner; Z,
`eq:corner-diagonal-identity`. -/
theorem corner_diagonal_coefficients {β : PositiveReal} {φ : RealMollifier}
    {p m : ℕ} (M : Model β φ.toFun) (c : ℝ) (s t : Fin p → ℝ≥0)
    (a : Fin (m + 2) → ℝ) (ha : StrictMono a) (ha0 : a 0 = c)
    (j : Vertices p (m + 1)) :
    limitKernel M (vertexLevels p (m + 1) j) c (vertexPoints c s t a j) =
      cornerCoefficients p m (terminalProbability M 0 c - 1)
        (terminalProbability M 0 c - 1 / 2) (terminalProbability M 0 c) j := by
  have : IsProbabilityMeasure (Q M 0 c 0) :=
    (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
  have htop (y : ℝ) (hy : y ≤ c) :
      limitKernel M 1 c y = terminalProbability M 0 c - 1 := by
    have hm : (Q M 0 c 0) {γ | y - c < γ} = 1 := by
      apply le_antisymm prob_le_one
      rw [← (endpoint_atomless_provider M 0 c).1]
      apply measure_mono
      intro γ hγ
      change y - c < γ
      change 0 < γ at hγ
      linarith only [hy, hγ]
    simp [limitKernel, entranceProbability, hm]
  have hbase : limitKernel M 0 c c = terminalProbability M 0 c - 1 / 2 := by
    simp [limitKernel, entranceProbability]
  have hright (y : ℝ) (hy : c < y) : limitKernel M 0 c y = terminalProbability M 0 c := by
    simp [limitKernel, entranceProbability, not_lt.mpr (sub_nonneg.mpr hy.le), ne_of_gt hy]
  refine Fin.addCases (fun r => ?_) (Fin.addCases (fun r => ?_)
    (Fin.addCases (fun r => ?_) (fun r => ?_))) j
  · simpa [vertexLevels, vertexPoints, cornerCoefficients] using htop (c - s r) (sub_le_self _ (s r).property)
  · simpa [vertexLevels, vertexPoints, cornerCoefficients] using htop (c - t r) (sub_le_self _ (t r).property)
  · have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simpa [vertexLevels, vertexPoints, cornerCoefficients] using htop c le_rfl
  · refine Fin.cases ?_ (fun i => ?_) r
    · simpa [vertexLevels, vertexPoints, cornerCoefficients, ha0] using hbase
    · have hc : c < a i.succ := ha0 ▸ ha (Fin.succ_pos i)
      simpa [vertexLevels, vertexPoints, cornerCoefficients] using hright (a i.succ) hc

/-- A later lower vertex has zero noise pairing once the mollifier support
lies below its separation from the corner; Z, `eq:J-diagonal-limit`. -/
theorem noise_pairing_eq_zero {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (c y : ℝ)
    (hsep : 2 * φ.radius * ε.val < y - c) :
    Integrable (fun t => psi φ ε (y + t - c) - psi φ ε (y - c))
      (Q M ⟨ε.val, ε.property.le⟩ y 0) ∧
    (∫ t, psi φ ε (y + t - c) - psi φ ε (y - c)
      ∂Q M ⟨ε.val, ε.property.le⟩ y 0) = 0 := by
  have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y 0) :=
    (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
  refine ⟨(noise_pairing_bound φ ε _ c y).1, integral_eq_zero_of_ae ?_⟩
  -- Both primitive arguments are beyond the positive edge of the support.
  have hsupport : 0 < 2 * φ.radius * ε.val :=
    mul_pos (mul_pos (by norm_num) φ.radius_pos) ε.property
  have hpsi (r : ℝ) (hr : 2 * φ.radius * ε.val < r) : psi φ ε r = 1 / 2 := by
    rw [(psi_properties_provider φ ε).2.2.2.2.2.2.2 r
      (hr.trans_le (le_abs_self r)), sign_pos (hsupport.trans hr), SignType.coe_one, mul_one]
  have hp : ∀ᵐ t ∂Q M ⟨ε.val, ε.property.le⟩ y 0, 0 < t :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
      (endpoint_atomless_provider M ⟨ε.val, ε.property.le⟩ y).1
  filter_upwards [hp] with t ht
  change psi φ ε (y + t - c) - psi φ ε (y - c) = 0
  rw [hpsi (y + t - c) (by linarith only [hsep, ht]), hpsi (y - c) hsep, sub_self]

/-- The corner noise kernel tends to one half at the corner and to zero
to its right; Z, `eq:J-diagonal-limit`, `eq:white-noise-identity`. -/
theorem noise_pairing_limit {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (c y : ℝ) (hy : c ≤ y) :
    ∀ᵐ M ∂P, (∀ ε : PositiveReal, Integrable
      (fun t => psi φ ε (y + t - c) - psi φ ε (y - c))
        (Q M ⟨ε.val, ε.property.le⟩ y 0)) ∧ Tendsto (fun ε : PositiveReal =>
      ∫ t, psi φ ε (y + t - c) - psi φ ε (y - c)
        ∂Q M ⟨ε.val, ε.property.le⟩ y 0) mollificationLimit
      (𝓝 (if y = c then (1 / 2 : ℝ) else 0)) := by
  have hi (M : Model β φ.toFun) (ε : PositiveReal) : Integrable
      (fun t => psi φ ε (y + t - c) - psi φ ε (y - c))
      (Q M ⟨ε.val, ε.property.le⟩ y 0) := by
    have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y 0) :=
      (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
    exact (noise_pairing_bound φ ε _ c y).1
  by_cases heq : y = c
  · subst y
    -- At the corner, retain TV convergence and the shrinking-interval estimate.
    filter_upwards [shifted_primitive_uniform P hB hind] with M hM
    refine ⟨hi M, ?_⟩
    have : IsProbabilityMeasure (Q M 0 c 0) :=
      (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
    have hp : ∀ᵐ t ∂Q M 0 c 0, 0 < t :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr (endpoint_atomless_provider M 0 c).1
    have hs : (∫ t, (1 / 2 : ℝ) * SignType.sign t ∂Q M 0 c 0) = 1 / 2 := by
      calc
        _ = ∫ _t, (1 / 2 : ℝ) ∂Q M 0 c 0 := integral_congr_ae (hp.mono fun t ht => by
          rw [sign_pos ht, SignType.coe_one, mul_one])
        _ = _ := by simp only [integral_const, probReal_univ, one_smul]
    have ht : Tendsto (fun ε : PositiveReal => ∫ t, psi φ ε t
        ∂Q M ⟨ε.val, ε.property.le⟩ c 0) mollificationLimit (𝓝 (1 / 2 : ℝ)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      have he := (tendsto_comap : Tendsto Subtype.val mollificationLimit (𝓝[>] (0 : ℝ))).eventually
        (hM {c} isCompact_singleton η hη)
      filter_upwards [he] with ε hε
      have h := (hε ε.property c 0 (mem_singleton c)).2.2
      simp only [zero_add, hs] at h
      exact h
    simpa only [sub_self, (psi_properties_provider φ _).2.2.2.2.2.2.1,
      sub_zero, add_sub_cancel_left, ↓reduceIte] using ht
  · -- Later vertices vanish exactly at the printed support threshold.
    refine Eventually.of_forall fun M => ⟨hi M, ?_⟩
    have hpos : 0 < y - c := sub_pos.mpr (lt_of_le_of_ne hy (Ne.symm heq))
    have he : ∀ᶠ ε : PositiveReal in mollificationLimit,
        2 * φ.radius * ε.val < y - c :=
      ((tendsto_comap : Tendsto Subtype.val mollificationLimit (𝓝[>] (0 : ℝ))).mono_right
        nhdsWithin_le_nhds |>.const_mul (2 * φ.radius)).eventually
        (by simpa only [mul_zero] using gt_mem_nhds hpos)
    simp only [heq, ↓reduceIte]
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with ε hε
    exact (noise_pairing_eq_zero M ε c y hε).2.symm

/-- Products of compact tests on independent coordinate blocks are compact;
Z, `rem:Stein-operators`. -/
theorem compact_mul_prod {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space E] [T2Space F] {f : E → ℝ} {g : F → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : E × F => f z.1 * g z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact)
  intro z hz
  exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hz).1,
    subset_tsupport _ (mul_ne_zero_iff.mp hz).2⟩

end KPZHorizon.Zhang.GAMMA
