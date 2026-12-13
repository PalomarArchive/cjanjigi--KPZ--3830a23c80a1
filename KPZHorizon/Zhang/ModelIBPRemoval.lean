module

public import KPZHorizon.Zhang.ModelIBPRemovalAux
public import GaussianAnalysis.Isonormal.MeasurePreserving

@[expose] public section

/-!
# Removal of the common terminal cutoff

The bounded replica kernels and the polynomial velocity dominator remove the
cutoffs in pinned ZH-E6 (35)–(38). Expected differentiation uses the already
proved uncut formula (39).
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Signed replica integration agrees with integration of the two densities
against the fixed reference product; pinned ZH-E6 (24), (36)–(37). -/
theorem pairing_integral_withDensity (φ : RealMollifier) (ε : PositiveReal)
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (p q : ℝ → ℝ)
    (hp : is_probability_density μ p) (hq : is_probability_density ν q)
    (hpm : Measurable p) (hqm : Measurable q) (k : Fin 2) (x y : ℝ) :
    Integrable (fun z : ℝ × ℝ => pairingIntegrand (psi φ ε) k x y z * (p z.1 * q z.2)) (μ.prod ν) ∧
    Integrable (pairingIntegrand (psi φ ε) k x y)
      ((μ.withDensity (fun s => ENNReal.ofReal (p s))).prod (ν.withDensity (fun t => ENNReal.ofReal (q t)))) ∧
    (∫ z, pairingIntegrand (psi φ ε) k x y z
      ∂(μ.withDensity (fun s => ENNReal.ofReal (p s))).prod
        (ν.withDensity (fun t => ENNReal.ofReal (q t)))) =
      ∫ z, pairingIntegrand (psi φ ε) k x y z * (p z.1 * q z.2) ∂μ.prod ν := by
  obtain ⟨_, _, hi, _, _⟩ := bounded_pairing_tv_provider μ ν p p q q hp hp hq hq
    (pairingIntegrand (psi φ ε) k x y) (continuous_pairingIntegrand φ ε k x y).measurable
    3 (pairingIntegrand_abs_le_three φ ε k x y)
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (p z.1) * ENNReal.ofReal (q z.2)) :=
    (hpm.ennreal_ofReal.comp measurable_fst).mul (hqm.ennreal_ofReal.comp measurable_snd)
  refine ⟨hi, ?_, ?_⟩
  · rw [prod_withDensity hpm.ennreal_ofReal hqm.ennreal_ofReal,
      integrable_withDensity_iff_integrable_smul' hm
        (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 _),
      ENNReal.toReal_ofReal (hq.1 _), smul_eq_mul, mul_comm] using hi
  rw [prod_withDensity hpm.ennreal_ofReal hqm.ennreal_ofReal]
  rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 _),
    ENNReal.toReal_ofReal (hq.1 _), smul_eq_mul, mul_comm]

/-- Jointly measurable probability densities give a measurable bounded replica
pairing; pinned ZH-E6 (20), (37)–(38). -/
theorem measurable_pairing_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (φ : RealMollifier) (ε : PositiveReal) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (p q : Ω → ℝ → ℝ) (hp : ∀ M, is_probability_density μ (p M))
    (hq : ∀ M, is_probability_density ν (q M))
    (hpm : Measurable (Function.uncurry p)) (hqm : Measurable (Function.uncurry q))
    (k : Fin 2) (x y : ℝ) :
    (∀ M, Integrable (pairingIntegrand (psi φ ε) k x y)
      ((μ.withDensity (fun s => ENNReal.ofReal (p M s))).prod (ν.withDensity (fun t => ENNReal.ofReal (q M t))))) ∧
    Measurable (fun M => ∫ z, pairingIntegrand (psi φ ε) k x y z
      ∂(μ.withDensity (fun s => ENNReal.ofReal (p M s))).prod
        (ν.withDensity (fun t => ENNReal.ofReal (q M t)))) := by
  have hm : Measurable (fun z : Ω × (ℝ × ℝ) => pairingIntegrand (psi φ ε) k x y z.2 *
      (p z.1 z.2.1 * q z.1 z.2.2)) :=
    ((continuous_pairingIntegrand φ ε k x y).measurable.comp measurable_snd).mul
      ((hpm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hqm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have he (M : Ω) := (pairing_integral_withDensity φ ε μ ν (p M) (q M) (hp M) (hq M)
    (hpm.comp (measurable_const.prodMk measurable_id))
    (hqm.comp (measurable_const.prodMk measurable_id)) k x y).2
  refine ⟨fun M => (he M).1, ?_⟩
  simp_rw [fun M => (he M).2]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Both cutoff replica laws converge in the full `L¹` convention, hence their
bounded pairing converges; pinned ZH-E6 (36)–(37). -/
theorem cutoff_pairing_converges {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (x y : Icc (-(A : ℝ)) A) (k : Fin 2) :
    let q := fun a k (L : CutoffScale A) => if k = 0 then
      smoothQ (scaledSmoothCutoff M ε A χ hχ L) a else Q M.val ⟨ε.val, ε.property.le⟩ a k
    (∀ L, Integrable (pairingIntegrand (psi φ ε) k x y) ((q y k L).prod (q x 0 L))) ∧
    Tendsto (fun L => ∫ z, pairingIntegrand (psi φ ε) k x y z ∂(q y k L).prod (q x 0 L))
      (Filter.comap Subtype.val atTop)
      (𝓝 (pairingKernel M.val ⟨ε.val, ε.property.le⟩ k x y
        ⟨psi φ ε, replica_pairing_integrable M.val ε k x y⟩)) := by
  have hs (i : Fin 2) : SFinite (reference β i) := by
    unfold reference
    split <;> infer_instance
  have : SFinite (reference β k) := hs k
  have : SFinite (reference β 0) := hs 0
  let p₀ := fun a (k : Fin 2) => density M.val ⟨ε.val, ε.property.le⟩ a k fullCutoff (zeroTilt β)
  let p := fun a (k : Fin 2) (L : CutoffScale A) t => if k = 0 then
    smoothDensity (scaledSmoothCutoff M ε A χ hχ L) a t else p₀ a k t
  have hp (a : Icc (-(A : ℝ)) A) (i : Fin 2) (L : CutoffScale A) :
      is_probability_density (reference β i) (p a i L) := by
    by_cases hi : i = 0
    · subst i
      exact smoothDensity_probability _ _
    · simpa only [p, ite_eq_right hi] using uncut_density_probability M.val _ a i
  have hpm (a : Icc (-(A : ℝ)) A) (i : Fin 2) (L : CutoffScale A) : Measurable (p a i L) := by
    by_cases hi : i = 0
    · subst i
      have hm := (measurable_smoothDensity_fixed (β := β) (φ := φ) ε A χ hχ L a).comp
        (show Measurable (fun t : ℝ => (M, t)) from measurable_const.prodMk measurable_id)
      change Measurable (p a 0 L) at hm
      exact hm
    · simpa only [p, p₀, ite_eq_right hi, Function.comp_def, id_eq] using
        (measurable_uncut_density (β := β) (φ := φ) ⟨ε.val, ε.property.le⟩ a i).comp
          (measurable_const.prodMk measurable_id)
  have hp₀ (a : ℝ) (i : Fin 2) := uncut_density_probability M.val ⟨ε.val, ε.property.le⟩ a i
  have hp₀m (a : ℝ) (i : Fin 2) : Measurable (p₀ a i) :=
    (measurable_uncut_density (β := β) (φ := φ) ⟨ε.val, ε.property.le⟩ a i).comp
      (measurable_const.prodMk measurable_id)
  have htv (a : Icc (-(A : ℝ)) A) (i : Fin 2) :
      Tendsto (fun L => ∫ t, |p a i L t - p₀ a i t| ∂reference β i)
        (Filter.comap Subtype.val atTop) (𝓝 0) := by
    by_cases hi : i = 0
    · subst i
      exact (smooth_tv_convergence_provider (realMollifier_is_mollifier φ) ε A χ hχ
        (fun M L => scaledSmoothCutoff M ε A χ hχ L) (fun _ _ => rfl) M a).2
    · simpa only [p, ite_eq_right hi, sub_self, abs_zero, integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : CutoffScale A => (0 : ℝ)) _ (𝓝 0))
  have hlim := ((htv y k).add (htv x 0)).const_mul 3
  have hrepr (L : CutoffScale A) := (pairing_integral_withDensity φ ε (reference β k) (reference β 0)
    (p y k L) (p x 0 L) (hp y k L) (hp x 0 L) (hpm y k L) (hpm x 0 L) k x y).2
  have hrepr₀ := (pairing_integral_withDensity φ ε (reference β k) (reference β 0)
    (p₀ y k) (p₀ x 0) (hp₀ y k) (hp₀ x 0) (hp₀m y k) (hp₀m x 0) k x y).2.2
  have hlaw (a : Icc (-(A : ℝ)) A) (i : Fin 2) (L : CutoffScale A) :
      (if i = 0 then smoothQ (scaledSmoothCutoff M ε A χ hχ L) a
        else Q M.val ⟨ε.val, ε.property.le⟩ a i) =
      (reference β i).withDensity (fun t => ENNReal.ofReal (p a i L t)) := by
    by_cases hi : i = 0
    · subst i; rfl
    · simp only [p, ite_eq_right hi]; rfl
  let K := fun L : CutoffScale A => ∫ z, pairingIntegrand (psi φ ε) k x y z
    ∂(if k = 0 then smoothQ (scaledSmoothCutoff M ε A χ hχ L) y
      else Q M.val ⟨ε.val, ε.property.le⟩ y k).prod
      (if (0 : Fin 2) = 0 then smoothQ (scaledSmoothCutoff M ε A χ hχ L) x
        else Q M.val ⟨ε.val, ε.property.le⟩ x 0)
  have hKL (L : CutoffScale A) : K L = ∫ z, pairingIntegrand (psi φ ε) k x y z *
      (p y k L z.1 * p x 0 L z.2) ∂(reference β k).prod (reference β 0) := by
    dsimp only [K]
    rw [hlaw y k L, hlaw x 0 L, (hrepr L).2]
  have hK₀ : pairingKernel M.val ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, replica_pairing_integrable M.val ε k x y⟩ =
      ∫ z, pairingIntegrand (psi φ ε) k x y z * (p₀ y k z.1 * p₀ x 0 z.2)
        ∂(reference β k).prod (reference β 0) := hrepr₀
  refine ⟨fun L => ?_, ?_⟩
  · dsimp only
    rw [hlaw y k L, hlaw x 0 L]
    exact (hrepr L).1
  change Tendsto K _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [hKL, hK₀, Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _)
  · intro L
    exact (bounded_pairing_tv_provider (reference β k) (reference β 0) (p₀ y k) (p y k L)
      (p₀ x 0) (p x 0 L) (hp₀ y k) (hp y k L) (hp₀ x 0) (hp x 0 L)
      (pairingIntegrand (psi φ ε) k x y) (continuous_pairingIntegrand φ ε k x y).measurable
      3 (pairingIntegrand_abs_le_three φ ε k x y)).2.2.2.2
  · simpa only [add_zero, mul_zero] using hlim

/-- The test factor has one polynomial majorant independent of the cutoff;
pinned ZH-E6 (8), (11), and the domination table before (38). -/
theorem common_cutoff_test_bound {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2) (test : BoundedGradientTest m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : CutoffScale A) (M : PolynomialModel β φ.toFun),
      |test.val (fun j => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j))| ≤
        C * (1 + envelope M) ^ 4 := by
  obtain ⟨C₀, hC₀, hl⟩ := smooth_log_endpoint_bounds_provider (β := β) (realMollifier_is_mollifier φ) ε A
  obtain ⟨D₀, hD₀, hv⟩ := hamiltonian_velocity_growth (β := β) (realMollifier_is_mollifier φ) ε A
  let C₁ := C₀ + D₀
  have hC₁ : 0 < C₁ := add_pos hC₀ hD₀
  have hf (L : CutoffScale A) (M : PolynomialModel β φ.toFun) (j : Fin m) :
      |cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)| ≤ C₁ * (1 + envelope M ^ 4) := by
    have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
    by_cases hk : k j = 0
    · simp only [cutoffLevelFreeEnergy, ite_eq_left hk]
      have hb := (hl M (scaledSmoothCutoff M ε A χ hχ L) (y j)).2
      have hp : 0 ≤ smoothEndpoint (scaledSmoothCutoff M ε A χ hχ L) (y j) :=
        integral_nonneg_of_ae ((ae_smoothQ_pos _ _).mono fun _ h => h.le)
      have hh : |smoothF (scaledSmoothCutoff M ε A χ hχ L) (y j)| ≤ C₀ * (1 + envelope M ^ 4) := by
        linarith only [hb, hp, abs_nonneg (Real.log (smoothZ (scaledSmoothCutoff M ε A χ hχ L) (y j) (zeroTilt β))),
          abs_nonneg (Real.log (smoothZ (scaledSmoothCutoff M ε A χ hχ L) (y j) (halfTilt β)))]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₀.le) (by positivity))
    · simp only [cutoffLevelFreeEnergy, ite_eq_right hk]
      have hb := hv M (y j) 0 le_rfl
      rw [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), add_zero, mul_one] at hb
      have hh : |environment M.val ⟨ε.val, ε.property.le⟩ 1 (y j)| ≤ D₀ * envelope M := by
        linarith only [hb, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) (y j) 0 0),
          abs_nonneg (velocity M.val ε (y j) 0), abs_nonneg (noise M.val ε 0 (y j))]
      have he : envelope M ≤ 1 + envelope M ^ 4 :=
        (le_self_pow₀ (one_le_envelope M) (by decide : 4 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
      exact hh.trans ((mul_le_mul_of_nonneg_left he hD₀.le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) (by positivity)))
  obtain ⟨B₀, hB₀⟩ := test.property.2
  let B : ℝ≥0 := ⟨max B₀ 0, le_max_right _ _⟩
  have hLip : LipschitzWith B test.val := lipschitzWith_of_nnnorm_fderiv_le
    (test.property.1.differentiable one_ne_zero) (fun u => by exact_mod_cast (hB₀ u).trans (le_max_left _ _))
  let C := 2 * B * C₁ + |test.val 0| + 1
  refine ⟨C, by dsimp only [C]; positivity, fun L M => ?_⟩
  have hvec : ‖(fun j => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j))‖ ≤ C₁ * (1 + envelope M ^ 4) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      simpa only [Real.norm_eq_abs] using hf L M j
  have hdist := hLip.norm_sub_le (fun j => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)) 0
  have hnorm := norm_sub_norm_le (test.val (fun j => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j))) (test.val 0)
  simp only [sub_zero, Real.norm_eq_abs] at hdist hnorm
  have h1 : (1 : ℝ) ≤ (1 + envelope M) ^ 4 := one_le_pow₀ (by have := one_le_envelope M; linarith)
  have h4 : envelope M ^ 4 ≤ (1 + envelope M) ^ 4 :=
    pow_le_pow_left₀ (show 0 ≤ envelope M from ENNReal.toReal_nonneg)
      (le_add_of_nonneg_left zero_le_one) 4
  have hmul := mul_le_mul_of_nonneg_left hvec B.coe_nonneg
  have hb := mul_le_mul_of_nonneg_left (add_le_add h1 h4) (mul_nonneg B.coe_nonneg hC₁.le)
  have hb' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |test.val 0| + 1)
  dsimp only [C]
  nlinarith only [hdist, hnorm, hmul, hb, hb']

/-- The spatial insertion average is measurable before cutoff removal;
pinned ZH-E6 (22), (35), (38). -/
theorem measurable_cutoff_velocity_average {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (L : CutoffScale A) (a : Icc (-(A : ℝ)) A) :
    (∀ M : PolynomialModel β φ.toFun, Integrable (velocity M.val ε a)
      (smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)) ∧
    Measurable (fun M : PolynomialModel β φ.toFun =>
      ∫ t, velocity M.val ε a t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) a) := by
  have hi (M : PolynomialModel β φ.toFun) := (smoothQ_probability_provider
    (scaledSmoothCutoff M ε A χ hχ L) a).2.2.2.2.2
  have hw := measurable_smoothWeight_fixed (β := β) (realMollifier_is_mollifier φ) ε
    (scaledCutoff χ L) (((scaled_cutoff_properties_provider A χ hχ).1 L).1.continuous.measurable) a (zeroTilt β)
  have hwm := hw.mul (measurable_velocity_joint ε a)
  simp only [Pi.mul_def] at hwm
  have hn := hwm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) |>.measurable
  have hd := hw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) |>.measurable
  refine ⟨hi, ?_⟩
  have he (M : PolynomialModel β φ.toFun) := (integral_smoothQ
    (scaledSmoothCutoff M ε A χ hχ L) a (velocity M.val ε a) (hi M)).2
  simp_rw [he]
  exact hn.div hd

/-- The guarded uncut replica kernel is measurable in the original model;
Z, `eq:covariance-kernel`, pinned ZH-E6 (38). -/
theorem measurable_pairingKernel {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (k : Fin 2) (x y : ℝ)
    (hi : ∀ M : Model β φ.toFun, Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)) :
    Measurable (fun M => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, hi M⟩) := by
  have hs (i : Fin 2) : SFinite (reference β i) := by unfold reference; split <;> infer_instance
  have : SFinite (reference β k) := hs k
  have : SFinite (reference β 0) := hs 0
  exact (measurable_pairing_withDensity φ ε (reference β k) (reference β 0)
    (fun M => density M ⟨ε.val, ε.property.le⟩ y k fullCutoff (zeroTilt β))
    (fun M => density M ⟨ε.val, ε.property.le⟩ x 0 fullCutoff (zeroTilt β))
    (fun M => uncut_density_probability M _ y k) (fun M => uncut_density_probability M _ x 0)
    (measurable_uncut_density _ y k) (measurable_uncut_density _ x 0) k x y).2

/-- The named mollified covariance kernel is measurable on the actual model
domain at every positive scale; Z, `eq:covariance-kernel`. -/
theorem measurable_mollifiedCovarianceKernel {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (k : Fin 2) (x y : ℝ) :
    Measurable (fun M : Model β φ.toFun => mollifiedCovarianceKernel M ε k x y) :=
  measurable_pairingKernel ε k x y (fun M => pairing_integrable M ε x y k)

/-- The common-cutoff replica pairing is measurable before dominated
convergence; pinned ZH-E6 (37)–(38). -/
theorem measurable_cutoff_pairing {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (L : CutoffScale A) (x y : Icc (-(A : ℝ)) A) (k : Fin 2) :
    (∀ M : PolynomialModel β φ.toFun, Integrable (pairingIntegrand (psi φ ε) k x y)
      ((if k = 0 then smoothQ (scaledSmoothCutoff M ε A χ hχ L) y
        else Q M.val ⟨ε.val, ε.property.le⟩ y k).prod (smoothQ (scaledSmoothCutoff M ε A χ hχ L) x))) ∧
    Measurable (fun M : PolynomialModel β φ.toFun => ∫ z, pairingIntegrand (psi φ ε) k x y z
      ∂(if k = 0 then smoothQ (scaledSmoothCutoff M ε A χ hχ L) y
        else Q M.val ⟨ε.val, ε.property.le⟩ y k).prod
          (smoothQ (scaledSmoothCutoff M ε A χ hχ L) x)) := by
  have hs (i : Fin 2) : SFinite (reference β i) := by unfold reference; split <;> infer_instance
  have : SFinite (reference β k) := hs k
  have : SFinite (reference β 0) := hs 0
  let p := fun (M : PolynomialModel β φ.toFun) t => if k = 0 then
    smoothDensity (scaledSmoothCutoff M ε A χ hχ L) y t
    else density M.val ⟨ε.val, ε.property.le⟩ y k fullCutoff (zeroTilt β) t
  have hp (M : PolynomialModel β φ.toFun) : is_probability_density (reference β k) (p M) := by
    by_cases hk : k = 0
    · subst k; exact smoothDensity_probability _ _
    · simpa only [p, ite_eq_right hk] using uncut_density_probability M.val _ y k
  have hpm : Measurable (Function.uncurry p) := by
    by_cases hk : k = 0
    · subst k; exact measurable_smoothDensity_fixed ε A χ hχ L y
    · have hm := (measurable_uncut_density (β := β) (φ := φ) ⟨ε.val, ε.property.le⟩ y k).comp
        (show Measurable (fun z : PolynomialModel β φ.toFun × ℝ => (z.1.val, z.2)) from
          (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      simpa only [p, Function.uncurry_def, ite_eq_right hk, Function.comp_def] using hm
  have hm := measurable_pairing_withDensity φ ε (reference β k) (reference β 0) p
    (fun M => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x) hp
    (fun M => smoothDensity_probability _ _) hpm (measurable_smoothDensity_fixed ε A χ hχ L x) k x y
  by_cases hk : k = 0
  · subst k; exact hm
  · simpa only [p, ite_eq_right hk, Q, truncatedQ, smoothQ] using hm

/-- Removing the common cutoff in the two sides of the replica identity;
pinned ZH-E6 (35)–(38). -/
theorem expected_ibp_on_polynomial_models {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (hξ : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.slopeTest ε r)) M = noise M.val ε i r)
    (A : ℝ≥0) {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let lhs := fun M : PolynomialModel β φ.toFun =>
      test.val (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun j => y j) k) *
        deriv (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0) x
    let rhs := fun M : PolynomialModel β φ.toFun =>
      ∑ j, testPartial test j (freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun i => y i) k) *
        pairingKernel M.val ⟨ε.val, ε.property.le⟩ (k j) x (y j)
          ⟨psi φ ε, replica_pairing_integrable M.val ε (k j) x (y j)⟩
    Integrable lhs P ∧ Integrable rhs P ∧ (∫ M, lhs M ∂P) = ∫ M, rhs M ∂P := by
  classical
  obtain ⟨χ, hχ⟩ := exists_cutoff_profile_provider
  let L : ℕ → CutoffScale A := fun n => ⟨(n : ℝ) + (A + 2), by have := Nat.cast_nonneg (α := ℝ) n; linarith⟩
  have hL : Tendsto L atTop (Filter.comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_add
      (tendsto_const_nhds (x := (A : ℝ) + 2)))
  let f := fun n j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ (L n) (y j) (k j)
  let T := fun n M => test.val (fun j => f n j M)
  let v := fun n (M : PolynomialModel β φ.toFun) =>
    ∫ t, velocity M.val ε x t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ (L n)) x
  let q := fun n (M : PolynomialModel β φ.toFun) => smoothQ (scaledSmoothCutoff M ε A χ hχ (L n))
  let qy := fun n M j => if k j = 0 then q n M (y j) else Q M.val ⟨ε.val, ε.property.le⟩ (y j) (k j)
  let K := fun n M j => ∫ z, pairingIntegrand (psi φ ε) (k j) x (y j) z ∂(qy n M j).prod (q n M x)
  let Fv := fun M : PolynomialModel β φ.toFun => freeEnergyVector M.val ⟨ε.val, ε.property.le⟩ (fun j => y j) k
  let Ku := fun (M : PolynomialModel β φ.toFun) j => pairingKernel M.val ⟨ε.val, ε.property.le⟩ (k j) x (y j)
    ⟨psi φ ε, replica_pairing_integrable M.val ε (k j) x (y j)⟩
  -- The free energies, velocity insertion, and bounded replica kernels converge pathwise.
  have hf (M : PolynomialModel β φ.toFun) (j : Fin m) :
      Tendsto (fun n => f n j M) atTop (𝓝 (Fv M j)) := by
    by_cases hk : k j = 0
    · simpa only [f, cutoffLevelFreeEnergy, ite_eq_left hk, Fv, freeEnergyVector, hk, Function.comp_def] using
        ((smooth_cutoff_convergence_provider (realMollifier_is_mollifier φ) ε A χ hχ
          (fun M L => scaledSmoothCutoff M ε A χ hχ L) (fun _ _ => rfl) M (y j)).2.2.1.comp hL)
    · have hk1 : k j = 1 := by omega
      simpa only [f, cutoffLevelFreeEnergy, ite_eq_right hk, Fv, freeEnergyVector, hk1,
        (terminal_level_provider M.val ⟨ε.val, ε.property.le⟩ (y j)).2.1] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => environment M.val ⟨ε.val, ε.property.le⟩ 1 (y j)) atTop _)
  have hvec (M : PolynomialModel β φ.toFun) := tendsto_pi_nhds.mpr (hf M)
  have hv (M : PolynomialModel β φ.toFun) : Tendsto (fun n => v n M) atTop
      (𝓝 (deriv (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0) x)) := by
    rw [(uncut_free_energy_hasDerivAt M ε x).2.deriv]
    exact (smooth_cutoff_convergence_provider (realMollifier_is_mollifier φ) ε A χ hχ
      (fun M L => scaledSmoothCutoff M ε A χ hχ L) (fun _ _ => rfl) M x).2.2.2.comp hL
  have hK (M : PolynomialModel β φ.toFun) (j : Fin m) : Tendsto (fun n => K n M j) atTop (𝓝 (Ku M j)) := by
    simpa only [K, Ku, qy, q, ite_true, Function.comp_def] using
      (cutoff_pairing_converges M ε A χ hχ x (y j) (k j)).2.comp hL
  -- Measurability is established for the actual pathwise versions.
  have hTm (n : ℕ) : AEStronglyMeasurable (T n) P := by
    obtain ⟨_, _, hT, _⟩ := common_cutoff_test_sobolev P hB W hW ε hEnv A χ hχ (L n) y k test
    exact hT.1.aestronglyMeasurable
  have hvm (n : ℕ) : Measurable (v n) := (measurable_cutoff_velocity_average ε A χ hχ (L n) x).2
  have hKm (n : ℕ) (j : Fin m) : Measurable (fun M => K n M j) :=
    (measurable_cutoff_pairing ε A χ hχ (L n) x (y j) (k j)).2
  have hfm (n : ℕ) : AEStronglyMeasurable (fun M => fun j => f n j M) P := by
    obtain ⟨_, hd, _, _⟩ := common_cutoff_test_sobolev P hB W hW ε hEnv A χ hχ (L n) y k test
    exact (MemLp.of_eval (p := 2) fun j => (hd j).1).aestronglyMeasurable
  -- PJ is a degree-nine polynomial in the Brownian envelope, uniformly in the cutoff.
  obtain ⟨CT, hCT, hbT⟩ := common_cutoff_test_bound (β := β) (φ := φ) ε A χ hχ y k test
  obtain ⟨CV, hCV, hbV⟩ := smooth_velocity_bound_provider (β := β) (realMollifier_is_mollifier φ) ε A
  let G := fun M : PolynomialModel β φ.toFun => (2 * CT * CV) * (1 + envelope M) ^ 9
  have hGi : Integrable G P := by
    have hh := (polynomial_exponential_envelope_memLp_two P hB 9 0 le_rfl).integrable (by norm_num)
    simpa only [zero_mul, Real.exp_zero, mul_one] using hh.const_mul (2 * CT * CV)
  have hbound (n : ℕ) (M : PolynomialModel β φ.toFun) : ‖T n M * v n M‖ ≤ G M := by
    have he : 0 ≤ envelope M := ENNReal.toReal_nonneg
    have h1 : envelope M ≤ (1 + envelope M) ^ 5 :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith only [he]) (by decide : 5 ≠ 0))
    have h5 : envelope M ^ 5 ≤ (1 + envelope M) ^ 5 := pow_le_pow_left₀ he (le_add_of_nonneg_left zero_le_one) 5
    have hb := (hbV M (scaledSmoothCutoff M ε A χ hχ (L n)) x).2
    have hvb : |v n M| ≤ 2 * CV * (1 + envelope M) ^ 5 := by
      have ha : |v n M| ≤ ∫ t, |velocity M.val ε x t| ∂q n M x := abs_integral_le_integral_abs
      have hm := mul_le_mul_of_nonneg_left (add_le_add h1 h5) hCV.le
      linarith only [ha, hb, hm, abs_nonneg (noise M.val ε 0 x)]
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (CT * (1 + envelope M) ^ 4) * (2 * CV * (1 + envelope M) ^ 5) :=
        mul_le_mul (hbT (L n) M) hvb (abs_nonneg _) (by positivity)
      _ = G M := by dsimp only [G]; ring
  have hleftPoint (M : PolynomialModel β φ.toFun) :=
    (test.property.1.continuous.tendsto (Fv M) |>.comp (hvec M)).mul (hv M)
  have hli := hGi.mono'
    (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hTm n).mul (hvm n).aestronglyMeasurable)
      (Eventually.of_forall hleftPoint))
    (Eventually.of_forall fun M => le_of_tendsto (hleftPoint M).norm (Eventually.of_forall fun n => hbound n M))
  have hleft := tendsto_integral_of_dominated_convergence G
    (fun n => (hTm n).mul (hvm n).aestronglyMeasurable)
    hGi (fun n => Eventually.of_forall fun M => hbound n M)
    (Eventually.of_forall hleftPoint)
  -- The right-hand summands are dominated by three times the gradient bound.
  obtain ⟨B₀, hB₀⟩ := test.property.2
  let B : ℝ := max B₀ 0
  have hBn : 0 ≤ B := le_max_right _ _
  have hpart (j : Fin m) (u : Fin m → ℝ) : |testPartial test j u| ≤ B := by
    have hb := ContinuousLinearMap.le_opNorm (fderiv ℝ test.val u) (Pi.single j 1)
    simp only [Pi.norm_single, norm_one, mul_one] at hb
    exact hb.trans ((hB₀ u).trans (le_max_left _ _))
  have hprob (n : ℕ) (M : PolynomialModel β φ.toFun) (j : Fin m) : IsProbabilityMeasure (qy n M j) := by
    dsimp only [qy]
    split_ifs
    · exact (smoothQ_probability_provider _ _).2.2.2.1
    · exact (truncatedQ_probability_provider M.val _ (y j) (k j) fullCutoff (zeroTilt β)).2
  have hKb (n : ℕ) (M : PolynomialModel β φ.toFun) (j : Fin m) : |K n M j| ≤ 3 := by
    have : IsProbabilityMeasure (qy n M j) := hprob n M j
    have : IsProbabilityMeasure (q n M x) := (smoothQ_probability_provider _ _).2.2.2.1
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (qy n M j).prod (q n M x))
        (f := pairingIntegrand (psi φ ε) (k j) x (y j)) (C := (3 : ℝ))
        (Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs] using pairingIntegrand_abs_le_three φ ε (k j) x (y j) z)
  have hrm (n : ℕ) : AEStronglyMeasurable (fun M => ∑ j, testPartial test j (fun i => f n i M) * K n M j) P :=
    Finset.univ.aestronglyMeasurable_fun_sum fun j _ =>
      (((test.property.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp_aestronglyMeasurable (hfm n)).mul
        (hKm n j).aestronglyMeasurable
  have hrb (n : ℕ) (M : PolynomialModel β φ.toFun) :
      ‖∑ j, testPartial test j (fun i => f n i M) * K n M j‖ ≤ ∑ _j : Fin m, B * 3 := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hpart j _) (hKb n M j) (abs_nonneg _) hBn
  have hrightPoint (M : PolynomialModel β φ.toFun) := tendsto_finsetSum Finset.univ (fun j _ =>
    ((((test.property.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := Pi.single j 1))).tendsto (Fv M)).comp
      (hvec M)).mul (hK M j))
  have hri := (integrable_const (μ := P) (∑ _j : Fin m, B * 3)).mono'
    (aestronglyMeasurable_of_tendsto_ae _ hrm (Eventually.of_forall hrightPoint))
    (Eventually.of_forall fun M => le_of_tendsto (hrightPoint M).norm (Eventually.of_forall fun n => hrb n M))
  have hright := tendsto_integral_of_dominated_convergence (fun _ : PolynomialModel β φ.toFun => ∑ _j : Fin m, B * 3)
    hrm (integrable_const _) (fun n => Eventually.of_forall fun M => hrb n M)
    (Eventually.of_forall hrightPoint)
  have heq (n : ℕ) : (∫ M, T n M * v n M ∂P) =
      ∫ M, ∑ j, testPartial test j (fun i => f n i M) * K n M j ∂P := by
    have he := (common_cutoff_pairing_ibp P hB W hW ε hEnv hξ A χ hχ (L n) y k test x).2.2.2
    refine he.trans (integral_congr_ae (Eventually.of_forall fun M => ?_))
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have : IsProbabilityMeasure (qy n M j) := hprob n M j
    have : IsProbabilityMeasure (q n M x) := (smoothQ_probability_provider _ _).2.2.2.1
    have hi : Integrable (pairingIntegrand (psi φ ε) (k j) x (y j)) ((qy n M j).prod (q n M x)) :=
      (measurable_cutoff_pairing ε A χ hχ (L n) x (y j) (k j)).1 M
    change _ = ∫ z, pairingIntegrand (psi φ ε) (k j) x (y j) z ∂(qy n M j).prod (q n M x)
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      by_cases hk : k j = 0
      · simp only [qy, ite_eq_left hk]; rfl
      · have hk1 : k j = 1 := by omega
        simp only [qy, ite_eq_right hk, hk1, (terminal_level_provider M.val ⟨ε.val, ε.property.le⟩ (y j)).2.2,
          show (1 : Fin 2) ≠ 0 by decide, ite_false]
  exact ⟨hli, hri, tendsto_nhds_unique (hleft.congr heq) hright⟩

/-- A bounded test derivative times the guarded replica kernel is integrable;
Z, `lem:mollified-ibp`, pinned ZH-E6 (20), (38). -/
theorem test_partial_pairing_integrable {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsFiniteMeasure P]
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (ε : PositiveReal) (x : ℝ) (j : Fin m)
    (hi : ∀ M : Model β φ.toFun, Integrable (pairingIntegrand (psi φ ε) (k j) x (y j))
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ (k j) x (y j))) :
    Integrable (fun M => testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
      pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j) ⟨psi φ ε, hi M⟩) P := by
  classical
  have hvec := measurable_freeEnergyVector (β := β) (φ := φ) ⟨ε.val, ε.property.le⟩ y k
  obtain ⟨B, hbound⟩ := test.property.2
  have hpm := (((test.property.1.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (Pi.single j 1 : Fin m → ℝ)))).measurable.comp hvec).mul
    (measurable_pairingKernel ε (k j) x (y j) (fun M => hi M))
  simp only [Pi.mul_def, Function.comp_def] at hpm
  apply (integrable_const (|B| * 3)).mono' hpm.aestronglyMeasurable
  exact Eventually.of_forall fun M => by
    rw [Real.norm_eq_abs, abs_mul]
    have hb := ContinuousLinearMap.le_opNorm (fderiv ℝ test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k))
      (Pi.single j 1)
    simp only [Pi.norm_single, norm_one, mul_one] at hb
    exact mul_le_mul ((hb.trans (hbound _)).trans (le_abs_self B))
      (pairingKernel_abs_le_three M ε (k j) x (y j) _) (abs_nonneg _) (abs_nonneg B)

/-- Exact mollified IBP with bounded-gradient tests; Z, `lem:mollified-ibp`.
Integrability of the normalized-density calculation is a conclusion, not an input.
The existential proofs merely guard the literal pairing-kernel integrals. -/
theorem mollified_ibp_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m) (y : Fin m → ℝ) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) (ε : PositiveReal) :
    ∃ hpair : ∀ (M : Model β φ.toFun) (x y : ℝ) (k : Fin 2),
      Integrable (pairingIntegrand (psi φ ε) k x y)
        (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y),
    ∀ x : ℝ,
      Integrable (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        F M ⟨ε.val, ε.property.le⟩ x 0) P ∧
      (∀ j, Integrable (fun M => testPartial test j
        (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j)
          ⟨psi φ ε, hpair M x (y j) (k j)⟩) P) ∧
      HasDerivAt (fun u => ∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        F M ⟨ε.val, ε.property.le⟩ u 0 ∂P)
        (∑ j, ∫ M, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j)
            ⟨psi φ ε, hpair M x (y j) (k j)⟩ ∂P) x := by
  classical
  let hp := fun (M : Model β φ.toFun) (x y : ℝ) (k : Fin 2) => replica_pairing_integrable M ε k x y
  refine ⟨hp, fun x => ?_⟩
  obtain ⟨hprod, hderiv⟩ := mollified_expected_derivative_provider P hB hind hm y k test ε
  have hpartial (j : Fin m) : Integrable (fun M =>
      testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j) ⟨psi φ ε, hp M x (y j) (k j)⟩) P :=
    test_partial_pairing_integrable P y k test ε x j (fun M => hp M x (y j) (k j))
  refine ⟨hprod x, hpartial, ?_⟩
  -- Restrict to the common full-measure polynomial domain and transport the isonormal process.
  obtain ⟨μ, ⟨hμ, hmap, hBμ⟩, _⟩ := polynomial_model_law_provider P hB
  have : IsProbabilityMeasure μ := hμ
  have hinc : MeasurePreserving (Subtype.val : PolynomialModel β φ.toFun → Model β φ.toFun) μ P :=
    ⟨measurable_subtype_coe, hmap⟩
  obtain ⟨W, hW, _, hrep⟩ := exists_isonormal_environment_provider P hB hind
  let Wμ := fun h (M : PolynomialModel β φ.toFun) => W h M.val
  have hWμ := isIsonormalProcess_comp_measurePreserving hinc hW
  have hEnvμ (i : Fin 2) (r : ℝ) : ∀ᵐ M ∂μ, Wμ (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r :=
    hinc.quasiMeasurePreserving.ae ((hrep ε i r).mono fun _ h => h.2)
  have hξμ (i : Fin 2) (r : ℝ) : ∀ᵐ M ∂μ, Wμ (PiLp.single 2 i (φ.slopeTest ε r)) M = noise M.val ε i r :=
    hinc.quasiMeasurePreserving.ae ((hrep ε i r).mono fun _ h => h.1)
  let A : ℝ≥0 := ⟨|x| + ∑ j, |y j| + 1, by positivity⟩
  have hx : x ∈ Icc (-(A : ℝ)) A := by
    have hs : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg (y j)
    change -(|x| + ∑ j, |y j| + 1) ≤ x ∧ x ≤ |x| + ∑ j, |y j| + 1
    constructor <;> linarith only [hs, neg_abs_le x, le_abs_self x]
  have hy (j : Fin m) : y j ∈ Icc (-(A : ℝ)) A := by
    have hs : |y j| ≤ ∑ i, |y i| := Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
    change -(|x| + ∑ i, |y i| + 1) ≤ y j ∧ y j ≤ |x| + ∑ i, |y i| + 1
    constructor <;> linarith only [hs, abs_nonneg x, neg_abs_le (y j), le_abs_self (y j)]
  have he := (expected_ibp_on_polynomial_models μ hBμ Wμ hWμ ε hEnvμ hξμ A (fun j => ⟨y j, hy j⟩) k test ⟨x, hx⟩).2.2
  -- The inclusion preserves both expectations; then restore the finite sum of integrals.
  have hs : MeasurableSet {M : Model β φ.toFun | polynomialEnvelope M < ∞} :=
    measurable_polynomialEnvelope measurableSet_Iio
  have hemb := MeasurableEmbedding.subtype_coe hs
  have heP : (∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
      deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P) =
      ∫ M, ∑ j, testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j) ⟨psi φ ε, hp M x (y j) (k j)⟩ ∂P := by
    exact (hinc.integral_comp hemb (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
      deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x)).symm.trans
      (he.trans (hinc.integral_comp hemb (fun M => ∑ j,
        testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j) ⟨psi φ ε, hp M x (y j) (k j)⟩)))
  rw [integral_finsetSum _ (fun j _ => hpartial j)] at heP
  rw [← heP]
  exact (hderiv x).2

end KPZHorizon.Zhang
