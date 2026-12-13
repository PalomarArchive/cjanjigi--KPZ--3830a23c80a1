module

public import KPZHorizon.Zhang.BurkeGammaSteinAux

@[expose] public section

/-!
# The corner Gamma identities

Z, `eq:global-Gamma-Stein` and `rem:Stein-operators`, at terminal level one.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open GaussianAnalysis.OneJumpLocalization
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

private theorem noise_identity_model {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {n : ℕ} (y : Fin n → ℝ) (k : Fin n → Fin 2)
    (test : BoundedGradientTest n) (ε : PositiveReal) (x : ℝ) :
    (∀ (M : Model β φ.toFun) j, Integrable (fun t => psi φ ε (y j + t - x) - psi φ ε (y j - x))
      (Q M ⟨ε.val, ε.property.le⟩ (y j) 0)) ∧
    Integrable (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * noise M ε 0 x) P ∧
    Integrable (fun M => ∑ j, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
      (if k j = 0 then ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
        ∂Q M ⟨ε.val, ε.property.le⟩ (y j) 0 else 0)) P ∧
    (∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * noise M ε 0 x ∂P) =
      ∫ M, ∑ j, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        (if k j = 0 then ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
          ∂Q M ⟨ε.val, ε.property.le⟩ (y j) 0 else 0) ∂P := by
  obtain ⟨μ, ⟨hμ, hmap, hBμ⟩, _⟩ := polynomial_model_law_provider P hB
  have : IsProbabilityMeasure μ := hμ
  have hinc : MeasurePreserving (Subtype.val : PolynomialModel β φ.toFun → Model β φ.toFun) μ P :=
    ⟨measurable_subtype_coe, hmap⟩
  have hs : MeasurableSet {M : Model β φ.toFun | polynomialEnvelope M < ∞} :=
    measurable_polynomialEnvelope measurableSet_Iio
  have hemb := MeasurableEmbedding.subtype_coe hs
  obtain ⟨W, hW, _, hrep⟩ := exists_isonormal_environment_provider P hB hind
  let Wμ := fun h (M : PolynomialModel β φ.toFun) => W h M.val
  have hWμ := isIsonormalProcess_comp_measurePreserving hinc hW
  have hEnvμ i r : ∀ᵐ M ∂μ, Wμ (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r :=
    hinc.quasiMeasurePreserving.ae ((hrep ε i r).mono fun _ h => h.2)
  let A : ℝ≥0 := ⟨∑ j, |y j| + 1, by positivity⟩
  have hy j : y j ∈ Icc (-(A : ℝ)) A := by
    have hs : |y j| ≤ ∑ i, |y i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
    change -(∑ i, |y i| + 1) ≤ y j ∧ y j ≤ ∑ i, |y i| + 1
    constructor <;> linarith only [hs, neg_abs_le (y j), le_abs_self (y j)]
  obtain ⟨_, hi, hri, he⟩ := GAMMA.noise_test_identity μ hBμ Wμ hWμ ε hEnvμ A
    (fun j => ⟨y j, hy j⟩) k test x
  have heq : (fun M => test.val (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ y k) *
      Wμ (PiLp.single 2 0 (φ.slopeTest ε x)) M) =ᵐ[μ]
      fun M => test.val (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ y k) * noise M.val ε 0 x :=
    (hinc.quasiMeasurePreserving.ae ((hrep ε 0 x).mono fun _ h => h.1)).mono fun _ h => congrArg (_ * ·) h
  refine ⟨fun M j => ?_, (hinc.integrable_comp_emb hemb).mp (hi.congr heq),
    (hinc.integrable_comp_emb hemb).mp hri, ?_⟩
  · have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ (y j) 0) :=
      (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
    exact (GAMMA.noise_pairing_bound φ ε _ x (y j)).1
  · exact (hinc.integral_comp hemb (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * noise M ε 0 x)).symm.trans
      ((integral_congr_ae heq).symm.trans (he.trans (hinc.integral_comp hemb (fun M =>
        ∑ j, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          (if k j = 0 then ∫ t, psi φ ε (y j + t - x) - psi φ ε (y j - x)
            ∂Q M ⟨ε.val, ε.property.le⟩ (y j) 0 else 0)))))

private theorem compact_test_limit {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ≥0 → Ω → E)
    (hm : ∀ ε, Measurable (q ε))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun ε : PositiveReal => q ⟨ε.val, ε.property.le⟩ ω)
      mollificationLimit (𝓝 (q 0 ω)))
    (f : E → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∀ ε, Integrable (fun ω => f (q ε ω)) P) ∧
    Tendsto (fun ε : PositiveReal => ∫ ω, f (q ⟨ε.val, ε.property.le⟩ ω) ∂P)
      mollificationLimit (𝓝 (∫ ω, f (q 0 ω) ∂P)) := by
  have : NeBot mollificationLimit := BurkeLayer.smoothing_filter_neBot
  have : mollificationLimit.IsCountablyGenerated := by unfold mollificationLimit; infer_instance
  obtain ⟨C, hb⟩ := hs.exists_bound_of_continuous hf
  have hmeas ε : AEStronglyMeasurable (fun ω => f (q ε ω)) P :=
    (hf.measurable.comp (hm ε)).aestronglyMeasurable
  exact ⟨fun ε => (integrable_const C).mono' (hmeas ε) (Eventually.of_forall fun ω => hb _),
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun ε => hmeas ⟨ε.val, ε.property.le⟩)
      (Eventually.of_forall fun _ => Eventually.of_forall fun ω => hb _)
      (integrable_const _) (ht.mono fun ω hω => hf.continuousAt.tendsto.comp hω)⟩

private theorem corner_gamma_positive_mesh {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 2) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (test : CornerTest p (m + 1)) :
    Integrable (fun M => G M 0 c * cornerVerticalPartial test (cornerVariables M c s t a) +
      (β.val⁻¹ - G M 0 c / β.val ^ 2) * test.val (cornerVariables M c s t a)) P ∧
    (∫ M, G M 0 c * cornerVerticalPartial test (cornerVariables M c s t a) +
      (β.val⁻¹ - G M 0 c / β.val ^ 2) * test.val (cornerVariables M c s t a) ∂P) = 0 := by
  classical
  have : NeBot mollificationLimit := BurkeLayer.smoothing_filter_neBot
  let y := GAMMA.vertexPoints c s t a
  let k := GAMMA.vertexLevels p (m + 1)
  let T := GAMMA.vertexTest β.val test
  let v := fun ε (M : Model β φ.toFun) => freeEnergyVector M ε y k
  let q := fun ε (M : Model β φ.toFun) =>
    (GAMMA.horizontalMap p (m + 1) (v ε M),
      Real.exp (β.val * GAMMA.verticalMap p (m + 1) (v ε M)))
  have hq ε : Measurable (q ε) :=
    (((GAMMA.horizontalMap p (m + 1)).continuous.measurable.comp
      (measurable_freeEnergyVector ε y k)).prodMk
      ((((GAMMA.verticalMap p (m + 1)).continuous.measurable.comp
        (measurable_freeEnergyVector ε y k)).const_mul β.val).exp))
  have hqt : ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => q ⟨ε.val, ε.property.le⟩ M)
      mollificationLimit (𝓝 (q 0 M)) := by
    filter_upwards [BurkeLayer.ae_free_energy_tendsto P hB] with M hM
    have hv := tendsto_pi_nhds.mpr fun j => hM (y j) (k j)
    exact ((GAMMA.horizontalMap p (m + 1)).continuous.tendsto _ |>.comp hv).prodMk_nhds
      ((Real.continuous_exp.tendsto _).comp
        (((GAMMA.verticalMap p (m + 1)).continuous.tendsto _ |>.comp hv).const_mul β.val))
  have hq0 M : q 0 M = cornerVariables M c s t a := GAMMA.vertex_corner_eq M c s t a ha0
  let A := fun M => test.val (q 0 M)
  let R := fun M => (q 0 M).2 * test.val (q 0 M)
  let V := fun M => (q 0 M).2 * cornerVerticalPartial test (q 0 M)
  let H := fun M => cornerHorizontalPartial test 0 (q 0 M)
  have hcV : Continuous (fun z => z.2 * cornerVerticalPartial test z) :=
    continuous_snd.mul ((test.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hcH : Continuous (cornerHorizontalPartial test 0) :=
    (test.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hA : Integrable A P := (compact_test_limit P q hq hqt test.val test.property.1.continuous test.property.2.1).1 0
  have hR : Integrable R P := (compact_test_limit P q hq hqt (fun z => z.2 * test.val z)
    (continuous_snd.mul test.property.1.continuous) test.property.2.1.mul_left).1 0
  have hV : Integrable V P := (compact_test_limit P q hq hqt _ hcV
    (test.property.2.1.fderiv_apply ℝ ((0, 0), 1)).mul_left).1 0
  have hH : Integrable H P := (compact_test_limit P q hq hqt _ hcH
    (test.property.2.1.fderiv_apply ℝ ((0, Pi.single 0 1), 0))).1 0
  -- The diagonal free-energy identity is the first half of the contraction.
  have hdiag := free_energy_identity_diagonal_provider P hB hind (by omega) y k T
    (GAMMA.bottomVertex 0) c (by simp [y, GAMMA.vertexPoints, GAMMA.bottomVertex, ha0])
  have hdpoint M : (∑ j, testPartial T j (v 0 M) * limitKernel M (k j) c (y j)) =
      -(β.val / 2) * V M + (1 / 2) * H M := by
    simp_rw [show ∀ j, limitKernel M (k j) c (y j) =
      GAMMA.cornerCoefficients p m (terminalProbability M 0 c - 1)
        (terminalProbability M 0 c - 1 / 2) (terminalProbability M 0 c) j from
          GAMMA.corner_diagonal_coefficients M c s t a ha ha0]
    have he := GAMMA.corner_contraction β.val test (v 0 M)
      (terminalProbability M 0 c - 1) (terminalProbability M 0 c - 1 / 2)
      (terminalProbability M 0 c)
    rw [he]
    dsimp only [V, H, q]
    ring
  have hdvalue : (∑ j, ∫ M, testPartial T j (v 0 M) * limitKernel M (k j) c (y j) ∂P) =
      -(β.val / 2) * (∫ M, V M ∂P) + (1 / 2) * ∫ M, H M ∂P := by
    rw [← integral_finsetSum _ (fun j _ => hdiag.2.1 j)]
    change (∫ M, ∑ j, testPartial T j (v 0 M) * limitKernel M (k j) c (y j) ∂P) = _
    simp_rw [hdpoint]
    rw [integral_add (hV.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]
  have hd := hdiag.2.2
  rw [hdvalue] at hd
  -- Pair the same pullback with level-zero white noise and remove mollification.
  let K := fun (ε : PositiveReal) (M : Model β φ.toFun) j => if k j = 0 then
    ∫ z, psi φ ε (y j + z - c) - psi φ ε (y j - c)
      ∂Q M ⟨ε.val, ε.property.le⟩ (y j) 0 else 0
  let W := GAMMA.cornerCoefficients p m 0 (1 / 2) 0
  have hKm ε j : Measurable (fun M => K ε M j) := by
    dsimp only [K]
    split_ifs
    · have hc : Continuous (psi φ ε) := by
        rw [psi_eq_covariancePrimitive_provider]
        exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
      exact (measurable_endpoint_integral ⟨ε.val, ε.property.le⟩ (y j) 0 _
        ((hc.measurable.comp (measurable_const.add measurable_snd |>.sub_const c)).sub measurable_const)
        1 (fun M z => by
          change |psi φ ε (y j + z - c) - psi φ ε (y j - c)| ≤ 1
          apply (abs_sub _ _).trans
          have hb := (psi_properties_provider φ ε).2.2.2.2.2.1
          linarith only [hb (y j + z - c), hb (y j - c)])).2
    · exact measurable_const
  have hKb ε M j : |K ε M j| ≤ 3 := by
    dsimp only [K]
    split_ifs
    · have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ (y j) 0) :=
        (truncatedQ_probability_provider _ _ _ _ fullCutoff (zeroTilt β)).2
      exact (GAMMA.noise_pairing_bound φ ε _ c (y j)).2.trans (by norm_num)
    · norm_num
  have hKt j : ∀ᵐ M ∂P, Tendsto (fun ε => K ε M j) mollificationLimit (𝓝 (W j)) := by
    refine Fin.addCases (fun r => ?_) (Fin.addCases (fun r => ?_)
      (Fin.addCases (fun r => ?_) (fun r => ?_))) j
    · exact Eventually.of_forall fun M => by simp [K, k, W, GAMMA.vertexLevels, GAMMA.cornerCoefficients]
    · exact Eventually.of_forall fun M => by simp [K, k, W, GAMMA.vertexLevels, GAMMA.cornerCoefficients]
    · have hr : r = 0 := Subsingleton.elim _ _
      subst r
      exact Eventually.of_forall fun M => by simp [K, k, W, GAMMA.vertexLevels, GAMMA.cornerCoefficients]
    · refine Fin.cases ?_ (fun i => ?_) r
      · filter_upwards [GAMMA.noise_pairing_limit P hB hind c c le_rfl] with M hM
        simpa [K, k, y, W, GAMMA.vertexLevels, GAMMA.vertexPoints, GAMMA.cornerCoefficients, ha0] using hM.2
      · have hc : c < a i.succ := ha0 ▸ ha (Fin.succ_pos i)
        filter_upwards [GAMMA.noise_pairing_limit P hB hind c (a i.succ) hc.le] with M hM
        simpa [K, k, y, W, GAMMA.vertexLevels, GAMMA.vertexPoints, GAMMA.cornerCoefficients, hc.ne'] using hM.2
  have hentry j := BurkeLayer.partial_kernel_expectation_limit P hB y k T j
    (fun ε M => K ε M j) (fun _ => W j) (fun ε => hKm ε j)
    (fun ε M => hKb ε M j) (hKt j)
  have hnpoint M : (∑ j, testPartial T j (v 0 M) * W j) =
      -(β.val / 2) * V M - (1 / 2) * H M := by
    have he := GAMMA.corner_contraction β.val test (v 0 M) 0 (1 / 2) 0
    rw [he]
    dsimp only [V, H, q]
    ring
  have hnvalue : (∑ j, ∫ M, testPartial T j (v 0 M) * W j ∂P) =
      -(β.val / 2) * (∫ M, V M ∂P) - (1 / 2) * ∫ M, H M ∂P := by
    rw [← integral_finsetSum _ (fun j _ => (hentry j).2.1)]
    change (∫ M, ∑ j, testPartial T j (v 0 M) * W j ∂P) = _
    simp_rw [hnpoint]
    rw [integral_sub (hV.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]
  have hnε ε : (∫ M, T.val (v ⟨ε.val, ε.property.le⟩ M) * noise M ε 0 c ∂P) =
      ∑ j, ∫ M, testPartial T j (v ⟨ε.val, ε.property.le⟩ M) * K ε M j ∂P := by
    rw [(noise_identity_model P hB hind y k T ε c).2.2.2,
      integral_finsetSum _ (fun j _ => (hentry j).1 ε)]
  have hn := (tendsto_finsetSum Finset.univ (fun j _ => (hentry j).2.2)).congr'
    (Eventually.of_forall fun ε => (hnε ε).symm)
  rw [hnvalue] at hn
  -- Add the contractions before using the first-jump derivative.
  have hfactor ε : (∫ M, T.val (v ⟨ε.val, ε.property.le⟩ M) *
      deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) c ∂P) +
      (∫ M, T.val (v ⟨ε.val, ε.property.le⟩ M) * noise M ε 0 c ∂P) =
      ∫ M, (1 - (q ⟨ε.val, ε.property.le⟩ M).2 / β.val) *
        test.val (q ⟨ε.val, ε.property.le⟩ M) ∂P := by
    rw [← integral_add (hdiag.1 ε) (noise_identity_model P hB hind y k T ε c).2.1]
    apply integral_congr_ae
    filter_upwards [(polynomial_envelope_tail_provider P hB).1] with M hM
    have he := GAMMA.first_jump_derivative ⟨M, hM⟩ ε c
    change deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) c + noise M ε 0 c =
      1 - G M ⟨ε.val, ε.property.le⟩ c / β.val at he
    have hg := GAMMA.vertex_vertical_eq M ⟨ε.val, ε.property.le⟩ c s t a ha0
    dsimp only [T, GAMMA.vertexTest, q, v] at hg ⊢
    rw [hg]
    rw [← mul_add, he]
    exact mul_comm _ _
  have hf := (compact_test_limit P q hq hqt (fun z => (1 - z.2 / β.val) * test.val z)
    ((continuous_const.sub (continuous_snd.div_const β.val)).mul test.property.1.continuous)
      test.property.2.1.mul_left).2
  have hsum := hd.add hn
  have hcombined := tendsto_nhds_unique (hsum.congr' (Eventually.of_forall hfactor)) hf
  have hfvalue : (∫ M, (1 - (q 0 M).2 / β.val) * test.val (q 0 M) ∂P) =
      (∫ M, A M ∂P) - (∫ M, R M ∂P) / β.val := by
    simp_rw [sub_mul, one_mul, div_mul_eq_mul_div]
    rw [integral_sub hA (hR.div_const _), integral_div]
  rw [hfvalue] at hcombined
  have hcancel := corner_gamma_cancellation β.val (∫ M, V M ∂P) (∫ M, H M ∂P)
    _ _ (∫ M, A M ∂P) (∫ M, R M ∂P) β.property.ne' rfl rfl hcombined
  have hform : (fun M => G M 0 c * cornerVerticalPartial test (cornerVariables M c s t a) +
      (β.val⁻¹ - G M 0 c / β.val ^ 2) * test.val (cornerVariables M c s t a)) =
      fun M => V M + (β.val⁻¹ * A M - R M / β.val ^ 2) := by
    funext M
    dsimp only [V, A, R]
    rw [hq0]
    dsimp only [cornerVariables]
    ring
  rw [hform]
  have hminus : Integrable (fun M => β.val⁻¹ * A M - R M / β.val ^ 2) P :=
    (hA.const_mul _).sub (hR.div_const _)
  refine ⟨hV.add hminus, ?_⟩
  rw [integral_add hV hminus,
    integral_sub (hA.const_mul β.val⁻¹) (hR.div_const (β.val ^ 2)), integral_const_mul, integral_div]
  exact hcancel

private noncomputable def liftEmptyCorner {p : ℕ} (test : CornerTest p 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hsχ : HasCompactSupport χ) : CornerTest p 1 := by
  let e : (((Fin p → ℝ) × (Fin 1 → ℝ)) × ℝ) ≃ₜ
      ((((Fin p → ℝ) × (Fin 0 → ℝ)) × ℝ) × ℝ) :=
    { toFun := fun z => (((z.1.1, 0), z.2), z.1.2 0)
      invFun := fun z => ((z.1.1.1, fun _ => z.2), z.1.2)
      left_inv := fun z => by
        refine Prod.ext (Prod.ext rfl ?_) rfl
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun z => by
        refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
        funext i
        exact Fin.elim0 i
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun z => test.val ((z.1.1, 0), z.2) * χ (z.1.2 0), ?_, ?_, ?_⟩
  · exact (test.property.1.comp (by fun_prop)).mul (hχ.comp (by fun_prop))
  · exact (GAMMA.compact_mul_prod test.property.2.1 hsχ).comp_homeomorph e
  · intro z hz
    exact test.property.2.2 ((tsupport_comp_subset_preimage test.val
      (show Continuous (fun z : ((Fin p → ℝ) × (Fin 1 → ℝ)) × ℝ =>
        ((z.1.1, (0 : Fin 0 → ℝ)), z.2)) by fun_prop))
        (tsupport_mul_subset_left hz))

private theorem liftEmptyCorner_vertical {p : ℕ} (test : CornerTest p 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hsχ : HasCompactSupport χ)
    (z : ((Fin p → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    cornerVerticalPartial (liftEmptyCorner test χ hχ hsχ) z =
      cornerVerticalPartial test ((z.1.1, 0), z.2) * χ (z.1.2 0) := by
  have hline := (hasDerivAt_const (0 : ℝ) z.1).prodMk ((hasDerivAt_id 0).const_add z.2)
  have hline0 := (hasDerivAt_const (0 : ℝ) (z.1.1, (0 : Fin 0 → ℝ))).prodMk
    ((hasDerivAt_id 0).const_add z.2)
  have hd₁ := ((liftEmptyCorner test χ hχ hsχ).property.1.differentiable one_ne_zero z).hasFDerivAt
  have h₁ := hd₁.comp_hasDerivAt_of_eq 0 hline (by simp only [id_eq, add_zero, Prod.mk.eta])
  have hd₀ := (test.property.1.differentiable one_ne_zero ((z.1.1, 0), z.2)).hasFDerivAt
  have h₀ := (hd₀.comp_hasDerivAt_of_eq 0 hline0 (by simp only [id_eq, add_zero])).mul_const (χ (z.1.2 0))
  exact h₁.unique h₀

/-- The vertical Stein identity, with the source's compact cutoff argument
for the empty horizontal mesh; Z, `eq:global-Gamma-Stein`. -/
theorem corner_gamma_stein_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (test : CornerTest p m) :
    Integrable (fun M => G M 0 c * cornerVerticalPartial test (cornerVariables M c s t a) +
      (β.val⁻¹ - G M 0 c / β.val ^ 2) * test.val (cornerVariables M c s t a)) P ∧
    (∫ M, G M 0 c * cornerVerticalPartial test (cornerVariables M c s t a) +
      (β.val⁻¹ - G M 0 c / β.val ^ 2) * test.val (cornerVariables M c s t a) ∂P) = 0 := by
  have _ := hst
  cases m with
  | succ m => exact corner_gamma_positive_mesh P hB hind c s t a ha ha0 test
  | zero =>
    obtain ⟨χ, hχ, hsχ, _, hbχ, hχone⟩ := exists_compact_c1_cutoff
      (isCompact_closedBall (0 : ℝ) 1) isOpen_univ (subset_univ _)
    let χn := fun n : ℕ => fun x : ℝ => χ ((1 / ((n : ℝ) + 1)) * x)
    have hχn n : ContDiff ℝ 1 (χn n) := hχ.comp (contDiff_const.mul contDiff_id)
    have hsχn n : HasCompactSupport (χn n) := hsχ.comp_homeomorph
      (Homeomorph.mulLeft₀ (1 / ((n : ℝ) + 1)) (by positivity))
    let testn := fun n => liftEmptyCorner test (χn n) (hχn n) (hsχn n)
    let b : Fin 2 → ℝ := ![c, c + 1]
    have hbm : StrictMono b := (Fin.strictMono_iff_lt_succ).mpr (fun i => by fin_cases i; simp [b])
    have hn n := corner_gamma_positive_mesh P hB hind c s t b hbm rfl (testn n)
    let f := fun z => z.2 * cornerVerticalPartial test z +
      (β.val⁻¹ - z.2 / β.val ^ 2) * test.val z
    have hc : Continuous f := by
      exact (continuous_snd.mul ((test.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).add
        ((continuous_const.sub (continuous_snd.div_const _)).mul test.property.1.continuous)
    have hs : HasCompactSupport f := (test.property.2.1.fderiv_apply ℝ ((0, 0), 1)).mul_left.add
      test.property.2.1.mul_left
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    have hm := (hc.measurable.comp (measurable_cornerVariables c s t a)).aestronglyMeasurable (μ := P)
    have hi : Integrable (fun M => f (cornerVariables M c s t a)) P :=
      (integrable_const C).mono' hm (Eventually.of_forall fun M => hC _)
    have he n (M : Model β φ.toFun) : G M 0 c * cornerVerticalPartial (testn n) (cornerVariables M c s t b) +
        (β.val⁻¹ - G M 0 c / β.val ^ 2) * (testn n).val (cornerVariables M c s t b) =
        f (cornerVariables M c s t a) * χn n (lowerVariables M b 0) := by
      rw [liftEmptyCorner_vertical]
      have hzero : lowerVariables M a = 0 := Subsingleton.elim _ _
      simp only [testn, liftEmptyCorner, cornerVariables, hzero, f]
      ring
    have hlim (M : Model β φ.toFun) : Tendsto (fun n => f (cornerVariables M c s t a) * χn n (lowerVariables M b 0))
        atTop (𝓝 (f (cornerVariables M c s t a))) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have hz := hχ.continuous.continuousAt.tendsto.comp (ht.mul_const (lowerVariables M b 0))
      have hzero : χ 0 = 1 := hχone 0 (by simp)
      simpa only [χn, Function.comp_def, zero_mul, hzero, mul_one] using hz.const_mul (f (cornerVariables M c s t a))
    have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => ((hn n).1.congr (Eventually.of_forall (he n))).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun M => by
        rw [norm_mul, Real.norm_eq_abs (χn n _), abs_of_nonneg (hbχ _).1]
        exact (mul_le_mul_of_nonneg_left (hbχ _).2 (norm_nonneg _)).trans (by simpa only [mul_one] using hC (cornerVariables M c s t a)))
      (integrable_const _) (Eventually.of_forall hlim)
    refine ⟨hi, ?_⟩
    have hz n : (∫ M, f (cornerVariables M c s t a) * χn n (lowerVariables M b 0) ∂P) = 0 :=
      (integral_congr_ae (Eventually.of_forall (he n))).symm.trans (hn n).2
    exact tendsto_nhds_unique ht ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall fun n => (hz n).symm))

private noncomputable def productCorner {p m : ℕ}
    (h : (Fin p → ℝ) × (Fin m → ℝ) → ℝ) (hh : is_compact_c1_test univ h)
    (ψ : ℝ → ℝ) (hψ : is_compact_c1_test (Ioi 0) ψ) : CornerTest p m :=
  ⟨fun z => h z.1 * ψ z.2, (hh.1.comp contDiff_fst).mul (hψ.1.comp contDiff_snd),
    GAMMA.compact_mul_prod hh.2.1 hψ.2.1,
    fun _ hz => hψ.2.2 ((tsupport_comp_subset_preimage ψ continuous_snd)
      (tsupport_mul_subset_right hz))⟩

private theorem productCorner_vertical {p m : ℕ}
    (h : (Fin p → ℝ) × (Fin m → ℝ) → ℝ) (hh : is_compact_c1_test univ h)
    (ψ : ℝ → ℝ) (hψ : is_compact_c1_test (Ioi 0) ψ)
    (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) :
    cornerVerticalPartial (productCorner h hh ψ hψ) z = h z.1 * deriv ψ z.2 := by
  have hl := (hasDerivAt_const (0 : ℝ) z.1).prodMk ((hasDerivAt_id 0).const_add z.2)
  have hd := ((productCorner h hh ψ hψ).property.1.differentiable one_ne_zero z).hasFDerivAt
  have h₁ := hd.comp_hasDerivAt_of_eq 0 hl (by simp only [id_eq, add_zero, Prod.mk.eta])
  have hψd := ((hψ.1.differentiable one_ne_zero z.2).hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id 0).const_add z.2) (by simp only [id_eq, add_zero])).const_mul (h z.1)
  simpa only [cornerVerticalPartial, Prod.zero_eq_mk, mul_one] using h₁.unique hψd

/-- The finite-measure Gamma characterization identifies the weighted law,
including weight zero; Z, `rem:Stein-operators`. -/
theorem corner_weighted_gamma_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c)
    (h : (Fin p → ℝ) × (Fin m → ℝ) → ℝ)
    (hh : Measurable h) (hh0 : ∀ z, 0 ≤ h z) (hhb : ∃ C : ℝ, ∀ z, h z ≤ C) :
    Integrable (fun M => h (upperVariables M c s t, lowerVariables M a)) P ∧
    (P.withDensity (fun M => ENNReal.ofReal
      (h (upperVariables M c s t, lowerVariables M a)))).map (fun M => G M 0 c) =
      ENNReal.ofReal (∫ M, h (upperVariables M c s t, lowerVariables M a) ∂P) •
        gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹ := by
  let Z := fun M : Model β φ.toFun => cornerVariables M c s t a
  have hZ : Measurable Z := measurable_cornerVariables c s t a
  let μ := P.map Z
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let ν := gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹
  have hshape : 0 < β.val⁻¹ := inv_pos.mpr β.property
  have hrate : 0 < (β.val ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos β.property)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure hshape hrate
  have hpos : ∀ᵐ z ∂μ, 0 < z.2 := (ae_map_iff hZ.aemeasurable
    (measurable_snd measurableSet_Ioi)).mpr (Eventually.of_forall fun M => (vertical_ratio_provider M 0 c).1)
  -- Compact weights give finite measures, to which the scalar characterization applies.
  have hprod : μ = (μ.map Prod.fst).prod ν := by
    apply eq_prod_of_compact_weighted_laws_aux univ (Ioi 0) isOpen_univ isOpen_Ioi μ ν
      (hpos.mono fun z hz => ⟨mem_univ _, hz⟩) (gammaMeasure_ae_pos_provider _ _ hshape hrate)
    intro w hw hwn
    obtain ⟨C, hb⟩ := hw.2.1.exists_bound_of_continuous hw.1.continuous
    have hwi : Integrable (fun z => w z.1) μ := (integrable_const C).mono'
      (hw.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hb _)
    let weight := fun z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ => Real.toNNReal (w z.1)
    have hwm : Measurable weight := (hw.1.continuous.measurable.comp measurable_fst).real_toNNReal
    have hwreal : Integrable (fun z => (weight z : ℝ)) μ := by
      simpa only [weight, Real.coe_toNNReal _ (hwn _)] using hwi
    let ρ := weightedLaw μ Prod.snd weight measurable_snd.aemeasurable hwm.aemeasurable
    have : IsFiniteMeasure ρ := isFiniteMeasure_weightedLaw_provider μ Prod.snd weight
      measurable_snd.aemeasurable hwreal
    have hρpos : ∀ᵐ g ∂ρ, 0 < g := (ae_map_iff
      (measurable_snd.aemeasurable.mono_ac (withDensity_absolutelyContinuous μ _)) measurableSet_Ioi).mpr
        ((withDensity_absolutelyContinuous μ _).ae_le hpos)
    have hchar : ρ = ρ univ • ν := (eq_smul_gammaMeasure_iff_stein_provider ρ _ _ hshape hrate hρpos).mpr (by
      intro ψ hψ
      have hiψ := integrable_gamma_stein_test ρ β.val⁻¹ (β.val ^ 2)⁻¹ ψ hψ
      refine ⟨hiψ, ?_⟩
      rw [(integral_weightedLaw_provider μ Prod.snd weight measurable_snd.aemeasurable
        hwm.aemeasurable _ hiψ).2]
      have hcorner := corner_gamma_stein_provider P hB hind c s t hst a ha ha0 (productCorner w hw ψ hψ)
      have he z : (weight z : ℝ) * (z.2 * deriv ψ z.2 +
          (β.val⁻¹ - (β.val ^ 2)⁻¹ * z.2) * ψ z.2) =
          z.2 * cornerVerticalPartial (productCorner w hw ψ hψ) z +
          (β.val⁻¹ - z.2 / β.val ^ 2) * (productCorner w hw ψ hψ).val z := by
        rw [productCorner_vertical, Real.coe_toNNReal _ (hwn _)]
        dsimp only [weight, productCorner]
        ring
      simp_rw [he]
      rw [integral_map hZ.aemeasurable]
      · exact hcorner.2
      · exact ((continuous_snd.mul
          (((productCorner w hw ψ hψ).property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).add
          ((continuous_const.sub (continuous_snd.div_const (β.val ^ 2))).mul
            (productCorner w hw ψ hψ).property.1.continuous)).aestronglyMeasurable)
    refine ⟨hwi, ?_⟩
    change ρ = ENNReal.ofReal (∫ z, w z.1 ∂μ) • ν
    rw [hchar, weightedLaw_univ_provider μ Prod.snd weight measurable_snd.aemeasurable hwreal]
    simp only [weight, Real.coe_toNNReal _ (hwn _)]
  -- The product law extends the compact-weight conclusion to bounded Borel weights.
  obtain ⟨C, hb⟩ := hhb
  have hhi : Integrable (fun z => h z.1) μ := (integrable_const C).mono'
    (hh.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _)]; exact hb _)
  have hi : Integrable (fun M => h (upperVariables M c s t, lowerVariables M a)) P :=
    (integrable_map_measure (hh.comp measurable_fst).aestronglyMeasurable hZ.aemeasurable).mp hhi
  refine ⟨hi, ?_⟩
  have hweight := weightedLaw_map_comp P Z Prod.snd (fun z => Real.toNNReal (h z.1)) hZ
    measurable_snd (hh.comp measurable_fst).real_toNNReal
  have hweight' : ((μ.withDensity (fun z => ENNReal.ofReal (h z.1))).map Prod.snd) =
      (P.withDensity (fun M => ENNReal.ofReal (h (upperVariables M c s t, lowerVariables M a)))).map
        (fun M => G M 0 c) := hweight
  rw [← hweight']
  rw [hprod, ← prod_withDensity_left (μ := μ.map Prod.fst) (ν := ν) hh.ennreal_ofReal,
    Measure.map_snd_prod, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_map_measure hh.aestronglyMeasurable measurable_fst.aemeasurable).mpr hhi)
      (Eventually.of_forall hh0), integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable]
  exact congrArg ENNReal.ofReal (integral_map hZ.aemeasurable hhi.aestronglyMeasurable)

end KPZHorizon.Zhang
