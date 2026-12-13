module

public import KPZHorizon.Zhang.ModelIBP

@[expose] public section

/-!
# Hilbert averages in the common-cutoff calculation

The endpoint-law form of the logarithmic gradient and its contractions,
as used in pinned ZH-E6 (23)–(25).
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open GaussianAnalysis.OneJumpLocalization
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The endpoint change of density applies to Hilbert-valued insertions too;
pinned ZH-E6 (14), (23). -/
theorem smoothQ_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (cut : SmoothCutoff M ε A)
    (a : Icc (-(A : ℝ)) A) (g : ℝ → E) (hg : Integrable g (smoothQ cut a)) :
    IntegrableOn (fun t => smoothWeight M ε cut.val a (zeroTilt β) t • g t) (Ioi 0) ∧
    (∫ t, g t ∂smoothQ cut a) = (smoothZ cut a (zeroTilt β))⁻¹ •
      ∫ t in Ioi 0, smoothWeight M ε cut.val a (zeroTilt β) t • g t := by
  have hp := smoothDensity_probability cut a
  have hZ : smoothZ cut a (zeroTilt β) ≠ 0 := (cut.property.2 a (zeroTilt β)).2.2.2.2.ne'
  have hrn (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) :=
    mul_nonneg β.property.le (Real.exp_nonneg _)
  have he (t : ℝ) :
      (β.val * Real.exp (-β.val * t)) • (smoothDensity cut a t • g t) =
        (smoothZ cut a (zeroTilt β))⁻¹ •
          (smoothWeight M ε cut.val a (zeroTilt β) t • g t) := by
    rw [smul_smul, smul_smul, smoothDensity_reference_mul, div_eq_inv_mul]
  have hi : Integrable g (smoothQ cut a) ↔
      IntegrableOn (fun t => smoothWeight M ε cut.val a (zeroTilt β) t • g t) (Ioi 0) := by
    change Integrable g ((reference β 0).withDensity _) ↔ _
    rw [integrable_withDensity_iff_integrable_smul₀' hp.2.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp.1 _)]
    change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).withDensity _) ↔ _
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hrn _), he]
    exact integrable_smul_iff (inv_ne_zero hZ) _
  refine ⟨hi.mp hg, ?_⟩
  change (∫ t, g t ∂(reference β 0).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.1 _)]
  change (∫ t, smoothDensity cut a t • g t
    ∂(volume.restrict (Ioi (0 : ℝ))).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hrn _), he, integral_smul]

/-- The single-jump energy loading has an integrable Hilbert norm under every
localized endpoint law; pinned ZH-E6 (15), (23). -/
theorem energyTest_integrable_smoothQ {β : PositiveReal} {φ : RealMollifier}
    {M : Model β φ.toFun} {ε : PositiveReal} {A : ℝ≥0}
    (cut : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) :
    Integrable (energyTest φ ε a 0) (smoothQ cut a) := by
  have hp := smoothQ_probability_provider cut a
  have : IsProbabilityMeasure (smoothQ cut a) := hp.2.2.2.1
  have hb : Integrable (fun t : ℝ => |(a : ℝ)| + 2 * |t| + 1) (smoothQ cut a) :=
    ((integrable_const _).add (hp.2.2.2.2.1.abs.const_mul 2)).add (integrable_const _)
  apply hb.mono' (loading_bounds_provider φ ε a).1.aestronglyMeasurable
  filter_upwards [ae_smoothQ_pos cut a] with t ht
  have hs := (loading_bounds_provider φ ε a).2.2.1 t ht.le
  have hnorm := norm_nonneg (energyTest φ ε a 0 t)
  rw [abs_of_pos ht]
  have hu : 0 ≤ |(a : ℝ)| + 2 * t := by positivity
  nlinarith only [hs, hnorm, hu, sq_nonneg (|(a : ℝ)| + 2 * t)]

/-- A scaled terminal cutoff vanishes beyond the common endpoint interval;
pinned ZH-E6 (6), (13). -/
theorem scaled_cutoff_weight_eq_zero {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) (t : ℝ)
    (ht : t ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) (2 * L.val + A)) :
    smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t = 0 := by
  have hL : 0 < L.val := (add_pos_of_nonneg_of_pos A.coe_nonneg zero_lt_one).trans L.property
  have htT : 2 * L.val + A < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
  have ha := a.property.1
  have hlarge : 2 * L.val ≤ a + t := by linarith only [htT, ha]
  have hz : scaledCutoff χ L (a + t) = 0 := by
    apply hχ.2.2.2.2.1
    rw [abs_of_nonneg (div_nonneg (by linarith only [hlarge, hL]) hL.le), le_div_iff₀ hL]
    exact hlarge
  simp only [smoothWeight, hz, zero_mul]

/-- The logarithmic cutoff gradient is precisely the endpoint-law average;
pinned ZH-E6 (15), (23). -/
theorem cutoff_free_energy_gradient {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) :
    (∀ M : PolynomialModel β φ.toFun, Integrable (energyTest φ ε a 0)
      (smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)) ∧
    GaussianSobolev.has_malliavin_derivative P W
      (fun M => smoothF (scaledSmoothCutoff M ε A χ hχ L) a)
      (fun M => ∫ t, energyTest φ ε a 0 t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) a) := by
  refine ⟨fun M => energyTest_integrable_smoothQ _ _, ?_⟩
  obtain ⟨_, _, D, hD, _, he⟩ := cutoff_free_energy_sobolev P hB W hW ε hEnv A χ hχ L a
  apply GaussianSobolev.has_derivative_congr hD EventuallyEq.rfl
  apply Eventually.of_forall
  intro M
  dsimp only
  rw [(he M).2, (smoothQ_integral_smul (scaledSmoothCutoff M ε A χ hχ L) a
    (energyTest φ ε a 0) (energyTest_integrable_smoothQ _ _)).2]
  congr 1
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (0 : ℝ) (2 * L.val + A) ⊆ Ioi 0 from fun _ ht => ht.1)
    (fun t ht => by rw [scaled_cutoff_weight_eq_zero M ε A χ hχ L a t ht, zero_smul])).symm

/-- Averaging the energy contraction gives the literal replica integrand;
pinned ZH-E6 (24). -/
theorem average_energy_pairing (φ : RealMollifier) (ε : PositiveReal)
    (q : Measure ℝ) (x y t : ℝ) (k : Fin 2)
    (hi : Integrable (energyTest φ ε y k) q)
    (ht : ∀ᵐ s ∂q, k = 1 → s = 0) :
    Integrable (fun s => pairingIntegrand (psi φ ε) k x y (s, t)) q ∧
    inner ℝ (∫ s, energyTest φ ε y k s ∂q) (spatialTest φ ε x t) =
      ∫ s, pairingIntegrand (psi φ ε) k x y (s, t) ∂q := by
  have he : (fun s => inner ℝ (energyTest φ ε y k s) (spatialTest φ ε x t)) =ᵐ[q]
      fun s => pairingIntegrand (psi φ ε) k x y (s, t) := ht.mono fun s hs =>
    pairing_provider φ ε x y s t k hs
  refine ⟨(hi.inner_const _).congr he, ?_⟩
  -- Commute the bounded linear pairing with the Bochner integral.
  rw [real_inner_comm, ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards [ht] with s hs
  rw [real_inner_comm, pairing_provider φ ε x y s t k hs]
  rfl

/-- The terminal coordinate retains its uncut, deterministic Hilbert loading;
pinned ZH-E6 (11), (15). -/
theorem cutoff_level_free_energy_gradient {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) (k : Fin 2) :
    (∀ M : PolynomialModel β φ.toFun, k = 0 → Integrable (energyTest φ ε a 0)
      (smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)) ∧
    GaussianSobolev.has_malliavin_derivative P W
      (fun M => cutoffLevelFreeEnergy M ε A χ hχ L a k)
      (fun M => if k = 0 then
        ∫ t, energyTest φ ε a 0 t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) a
        else energyTest φ ε a k 0) := by
  refine ⟨fun M _ => energyTest_integrable_smoothQ _ _, ?_⟩
  by_cases hk : k = 0
  · simpa only [cutoffLevelFreeEnergy, ite_eq_left hk] using
      (cutoff_free_energy_gradient P hB W hW ε hEnv A χ hχ L a).2
  · have hd := GaussianSobolev.has_derivative_congr
      (GaussianSobolev.isonormal_coordinate_provider P W hW
        (PiLp.single 2 1 (φ.intervalTest ε a))) (hEnv 1 a) EventuallyEq.rfl
    simpa only [cutoffLevelFreeEnergy, energyTest, ite_eq_right hk] using hd

/-- The law of a common cutoff is supported in the common endpoint interval;
pinned ZH-E6 (13), used for the signed Fubini step in (23). -/
theorem smoothQ_compact_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) (g : ℝ → E)
    (hg : Integrable g (smoothQ (scaledSmoothCutoff M ε A χ hχ L) a)) :
    IntegrableOn (fun t => (β.val * Real.exp (-β.val * t) *
      smoothDensity (scaledSmoothCutoff M ε A χ hχ L) a t) • g t)
      (Ioc (0 : ℝ) (2 * L.val + A)) ∧
    (∫ t, g t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) a) =
      ∫ t in Ioc (0 : ℝ) (2 * L.val + A),
        (β.val * Real.exp (-β.val * t) *
          smoothDensity (scaledSmoothCutoff M ε A χ hχ L) a t) • g t := by
  have hi := ((smoothQ_integral_smul (scaledSmoothCutoff M ε A χ hχ L) a g hg).1.mono_set
    (show Ioc (0 : ℝ) (2 * L.val + A) ⊆ Ioi 0 from fun _ ht => ht.1)).smul
      (smoothZ (scaledSmoothCutoff M ε A χ hχ L) a (zeroTilt β))⁻¹
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, smoothDensity_reference_mul, div_eq_inv_mul, mul_smul, Pi.smul_def] using hi
  rw [(smoothQ_integral_smul (scaledSmoothCutoff M ε A χ hχ L) a g hg).2]
  simp_rw [smoothDensity_reference_mul, div_eq_inv_mul, mul_smul]
  rw [integral_smul]
  congr 1
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (0 : ℝ) (2 * L.val + A) ⊆ Ioi 0 from fun _ ht => ht.1)
    (fun t ht => by
      change smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t • g t = 0
      rw [scaled_cutoff_weight_eq_zero M ε A χ hχ L a t ht, zero_smul])

/-- The continuous convolution velocity is jointly measurable in the paths and
the endpoint; pinned ZH-E6 (20)–(23). -/
theorem measurable_velocity_joint {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (a : ℝ) :
    Measurable (fun z : PolynomialModel β φ.toFun × ℝ => velocity z.1.val ε a z.2) := by
  have hn (i : Fin 2) : Measurable (fun z : PolynomialModel β φ.toFun × ℝ => noise z.1.val ε i z.2) := by
    have hm : Measurable (fun z : (PolynomialModel β φ.toFun × ℝ) × ℝ =>
        slopeIntegrand φ.toFun ε z.1.1.val i z.1.2 z.2) := by
      have hp : Measurable (fun z : (PolynomialModel β φ.toFun × ℝ) × ℝ => originalPath z.1.1.val i) :=
        (measurable_originalPath i).comp
          (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
      have he : Measurable (fun z : (PolynomialModel β φ.toFun × ℝ) × ℝ => z.1.1.val.val i z.2) :=
        continuous_eval.measurable.comp (hp.prodMk measurable_snd)
      exact (measurable_const.mul ((measurable_deriv φ.toFun).comp
        (((measurable_snd.comp measurable_fst).sub measurable_snd).div_const ε.val))).mul he
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  exact ((hn 0).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
    ((hn 0).comp (measurable_fst.prodMk measurable_const)) |>.add
      ((hn 1).comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))

/-- A common deterministic cutoff has a jointly measurable normalized density;
pinned ZH-E6 (20)–(23). -/
theorem measurable_smoothDensity_fixed {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (L : CutoffScale A) (a : Icc (-(A : ℝ)) A) :
    Measurable (fun z : PolynomialModel β φ.toFun × ℝ =>
      smoothDensity (scaledSmoothCutoff z.1 ε A χ hχ L) a z.2) := by
  have hw := measurable_smoothWeight_fixed (β := β) (realMollifier_is_mollifier φ) ε
    (scaledCutoff χ L) (((scaled_cutoff_properties_provider A χ hχ).1 L).1.continuous.measurable)
    a (zeroTilt β)
  have hZ : Measurable (fun M : PolynomialModel β φ.toFun =>
      smoothZ (scaledSmoothCutoff M ε A χ hχ L) a (zeroTilt β)) :=
    hw.stronglyMeasurable.integral_prod_right.measurable
  have he : Measurable (fun z : PolynomialModel β φ.toFun × ℝ =>
      smoothWeight z.1.val ε (scaledCutoff χ L) a (zeroTilt β) z.2 /
        ((β.val * Real.exp (-β.val * z.2)) *
          smoothZ (scaledSmoothCutoff z.1 ε A χ hχ L) a (zeroTilt β))) :=
    hw.div ((measurable_const.mul (measurable_const.mul measurable_snd).exp).mul (hZ.comp measurable_fst))
  convert he using 1
  ext z
  have hz := smoothDensity_reference_mul (scaledSmoothCutoff z.1 ε A χ hχ L) a z.2
  have hd : β.val * Real.exp (-β.val * z.2) ≠ 0 :=
    mul_ne_zero β.property.ne' (Real.exp_pos _).ne'
  have hzp : smoothZ (scaledSmoothCutoff z.1 ε A χ hχ L) a (zeroTilt β) ≠ 0 :=
    ((scaledSmoothCutoff z.1 ε A χ hχ L).property.2 a (zeroTilt β)).2.2.2.2.ne'
  apply (eq_div_iff (mul_ne_zero hd hzp)).mpr
  calc
    _ = (β.val * Real.exp (-β.val * z.2) *
        smoothDensity (scaledSmoothCutoff z.1 ε A χ hχ L) a z.2) *
        smoothZ (scaledSmoothCutoff z.1 ε A χ hχ L) a (zeroTilt β) := by ring
    _ = _ := by rw [hz, div_mul_cancel₀ _ hzp]; rfl

/-- Absolute integrability of the two signed common-cutoff contractions;
pinned ZH-E6 (20)–(22), before the Fubini step in (23). -/
theorem integrable_cutoff_contractions {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (L : CutoffScale A) (x : Icc (-(A : ℝ)) A)
    (T : PolynomialModel β φ.toFun → ℝ)
    (grad Dx : PolynomialModel β φ.toFun → OneLevelNoise)
    (hTm : AEStronglyMeasurable T P) (hgrad : AEStronglyMeasurable grad P)
    (hDxm : AEStronglyMeasurable Dx P)
    (G : PolynomialModel β φ.toFun → ℝ) (hG : MemLp G 2 P)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2 * L.val + A)), ∀ M,
      |T M * smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t| +
        ‖smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t • grad M +
          T M • ((β.val * smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t) •
            (energyTest φ ε x 0 t - Dx M))‖ ≤ G M) :
    Integrable (fun z : ℝ × PolynomialModel β φ.toFun =>
      (β.val * Real.exp (-β.val * z.1)) *
        (T z.2 * smoothDensity (scaledSmoothCutoff z.2 ε A χ hχ L) x z.1 *
          velocity z.2.val ε x z.1)) ((volume.restrict (Ioc (0 : ℝ) (2 * L.val + A))).prod P) ∧
    Integrable (fun z : ℝ × PolynomialModel β φ.toFun =>
      (β.val * Real.exp (-β.val * z.1)) *
        inner ℝ (smoothDensity (scaledSmoothCutoff z.2 ε A χ hχ L) x z.1 • grad z.2 +
          T z.2 • ((β.val * smoothDensity (scaledSmoothCutoff z.2 ε A χ hχ L) x z.1) •
            (energyTest φ ε x 0 z.1 - Dx z.2))) (spatialTest φ ε x z.1))
        ((volume.restrict (Ioc (0 : ℝ) (2 * L.val + A))).prod P) := by
  let ν := volume.restrict (Ioc (0 : ℝ) (2 * L.val + A))
  let ρ := fun t (M : PolynomialModel β φ.toFun) => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t
  let d := fun t : ℝ => β.val * Real.exp (-β.val * t)
  let DG := fun t M => ρ t M • grad M + T M • ((β.val * ρ t M) • (energyTest φ ε x 0 t - Dx M))
  let U := fun z : ℝ × PolynomialModel β φ.toFun => d z.1 * (T z.2 * ρ z.1 z.2 * velocity z.2.val ε x z.1)
  let V := fun z : ℝ × PolynomialModel β φ.toFun => d z.1 * inner ℝ (DG z.1 z.2) (spatialTest φ ε x z.1)
  have hρ := (measurable_smoothDensity_fixed (β := β) (φ := φ) ε A χ hχ L x).comp
    (measurable_swap : Measurable (Prod.swap : ℝ × PolynomialModel β φ.toFun → _))
  change Measurable (fun z : ℝ × PolynomialModel β φ.toFun => ρ z.1 z.2) at hρ
  have hdm : Measurable d := measurable_const.mul (measurable_const.mul measurable_id).exp
  have hUm : AEStronglyMeasurable U (ν.prod P) :=
    (hdm.comp measurable_fst).aestronglyMeasurable.mul
      ((hTm.comp_snd).mul hρ.aestronglyMeasurable |>.mul
        ((measurable_velocity_joint ε x).comp measurable_swap).aestronglyMeasurable)
  have hDGm : AEStronglyMeasurable (fun z : ℝ × PolynomialModel β φ.toFun => DG z.1 z.2) (ν.prod P) :=
    (hρ.aestronglyMeasurable.smul (hgrad.comp_snd)).add
      ((hTm.comp_snd).smul ((aestronglyMeasurable_const.mul hρ.aestronglyMeasurable).smul
        (((loading_bounds_provider φ ε x).1.aestronglyMeasurable.comp_fst).sub
          (hDxm.comp_snd))))
  have hVm : AEStronglyMeasurable V (ν.prod P) :=
    (hdm.comp measurable_fst).aestronglyMeasurable.mul
      (hDGm.inner ((loading_bounds_provider φ ε x).2.1.aestronglyMeasurable.comp_fst))
  -- The endpoint-independent graph bound supplies absolute integrability.
  let K := Real.sqrt 5 * ‖φ.slopeTest ε 0‖
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ d t ∧ d t ≤ β.val := by
    refine ⟨mul_nonneg β.property.le (Real.exp_nonneg _), ?_⟩
    exact mul_le_of_le_one_right β.property.le (Real.exp_le_one_iff.mpr (by nlinarith only [β.property, ht]))
  have hE : MemLp (fun M : PolynomialModel β φ.toFun => envelope M) 2 P := by
    have hh := (polynomial_exponential_envelope_memLp_two P hB 1 0 le_rfl).sub (memLp_const (1 : ℝ))
    convert hh using 1
    ext M
    simp only [pow_one, zero_mul, Real.exp_zero, mul_one, Pi.sub_apply]
    ring
  have hGP : Integrable (fun M => |G M| * envelope M) P := hG.norm.integrable_mul hE
  obtain ⟨C, hC, hv⟩ := hamiltonian_velocity_growth (β := β) (realMollifier_is_mollifier φ) ε A
  let R := C * (1 + (2 * L.val + A) ^ (3 / 4 : ℝ))
  have hbounds : ∀ᵐ z : ℝ × PolynomialModel β φ.toFun ∂ν.prod P,
      ‖U z‖ ≤ β.val * R * (|G z.2| * envelope z.2) ∧
      ‖V z‖ ≤ β.val * K * |G z.2| := by
    have hh : ∀ᵐ z : ℝ × PolynomialModel β φ.toFun ∂ν.prod P,
        |T z.2 * ρ z.1 z.2| + ‖DG z.1 z.2‖ ≤ G z.2 :=
      (Measure.quasiMeasurePreserving_fst.ae hbound).mono fun z hz => hz z.2
    filter_upwards [hh,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz ht
    have hρb : |T z.2 * ρ z.1 z.2| ≤ |G z.2| :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hz.trans (le_abs_self _))
    have hDb : ‖DG z.1 z.2‖ ≤ |G z.2| :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hz.trans (le_abs_self _))
    have hvel : |velocity z.2.val ε x z.1| ≤ R * envelope z.2 := by
      have hh := hv z.2 x z.1 ht.1.le
      have hp := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hb : |velocity z.2.val ε x z.1| ≤ C * envelope z.2 * (1 + z.1 ^ (3 / 4 : ℝ)) := by
        linarith only [hh, abs_nonneg (hamiltonian (environment z.2.val ⟨ε.val, ε.property.le⟩) x 0 z.1),
          abs_nonneg (noise z.2.val ε 0 x), abs_nonneg (environment z.2.val ⟨ε.val, ε.property.le⟩ 1 x)]
      have hp' : 1 + z.1 ^ (3 / 4 : ℝ) ≤ 1 + (2 * L.val + A) ^ (3 / 4 : ℝ) :=
        by linarith only [hp]
      calc
        _ ≤ C * envelope z.2 * (1 + z.1 ^ (3 / 4 : ℝ)) := hb
        _ ≤ C * envelope z.2 * (1 + (2 * L.val + A) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp' (mul_nonneg hC.le (show 0 ≤ envelope z.2 from ENNReal.toReal_nonneg))
        _ = R * envelope z.2 := by dsimp only [R]; ring
    constructor
    · dsimp only [U]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hd z.1 ht.1).1, norm_mul, norm_mul,
        ← norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hd z.1 ht.1).2 (mul_le_mul hρb hvel (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) β.property.le).trans_eq (by ring)
    · dsimp only [V]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hd z.1 ht.1).1]
      exact (mul_le_mul (hd z.1 ht.1).2
        ((norm_inner_le_norm _ _).trans (mul_le_mul hDb ((loading_bounds_provider φ ε x).2.2.2 z.1).2
          (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _) β.property.le).trans_eq (by ring)
  have hUi : Integrable U (ν.prod P) :=
    ((hGP.const_mul (β.val * R)).comp_snd ν).mono' hUm (hbounds.mono fun _ hz => hz.1)
  have hVi : Integrable V (ν.prod P) :=
    (((hG.integrable (by norm_num)).norm.const_mul (β.val * K)).comp_snd ν).mono'
      hVm (hbounds.mono fun _ hz => hz.2)
  exact ⟨hUi, hVi⟩

/-- Integrating Gaussian duality over the endpoint removes the centered-density
term. This is the signed Fubini and cancellation step of pinned ZH-E6 (23). -/
theorem common_cutoff_integrated_ibp {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (hξ : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.slopeTest ε r)) M = noise M.val ε i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
    let T := fun M => test.val (fun j => f j M)
    let q := fun M => smoothQ (scaledSmoothCutoff M ε A χ hχ L) x
    ∃ D : Fin m → PolynomialModel β φ.toFun → OneLevelNoise,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W (f j) (D j)) ∧
      (∀ M, Integrable (velocity M.val ε x) (q M) ∧
        Integrable (fun t => inner ℝ (∑ j, testPartial test j (fun i => f i M) • D j M)
          (spatialTest φ ε x t)) (q M)) ∧
      Integrable (fun M => T M * (∫ t, velocity M.val ε x t ∂q M)) P ∧
      Integrable (fun M => ∫ t, inner ℝ (∑ j, testPartial test j (fun i => f i M) • D j M)
        (spatialTest φ ε x t) ∂q M) P ∧
      (∫ M, T M * (∫ t, velocity M.val ε x t ∂q M) ∂P) =
        ∫ M, (∫ t, inner ℝ (∑ j, testPartial test j (fun i => f i M) • D j M)
          (spatialTest φ ε x t) ∂q M) ∂P := by
  classical
  let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
  let T := fun M => test.val (fun j => f j M)
  let q := fun M : PolynomialModel β φ.toFun => smoothQ (scaledSmoothCutoff M ε A χ hχ L) x
  let ν := volume.restrict (Ioc (0 : ℝ) (2 * L.val + A))
  let ρ := fun t (M : PolynomialModel β φ.toFun) => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t
  let d := fun t : ℝ => β.val * Real.exp (-β.val * t)
  obtain ⟨D, Dx, hD, hDx, G, hG, he⟩ := common_cutoff_gaussian_ibp
    P hB W hW ε hEnv hξ A χ hχ L y k test x
  let grad := fun M => ∑ j, testPartial test j (fun i => f i M) • D j M
  let DG := fun t M => ρ t M • grad M + T M • ((β.val * ρ t M) • (energyTest φ ε x 0 t - Dx M))
  let U := fun z : ℝ × PolynomialModel β φ.toFun => d z.1 * (T z.2 * ρ z.1 z.2 * velocity z.2.val ε x z.1)
  let V := fun z : ℝ × PolynomialModel β φ.toFun => d z.1 * inner ℝ (DG z.1 z.2) (spatialTest φ ε x z.1)
  -- All the random factors are jointly measurable before signed integration.
  have hfm : AEStronglyMeasurable (fun M => fun j => f j M) P :=
    (MemLp.of_eval (p := 2) fun j => (hD j).1).aestronglyMeasurable
  have hTm := test.property.1.continuous.comp_aestronglyMeasurable hfm
  have hgrad : AEStronglyMeasurable grad P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (((test.property.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp_aestronglyMeasurable hfm).smul
      (hD j).2.1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂ν, ∀ M, |T M * ρ t M| + ‖DG t M‖ ≤ G M :=
    he.mono fun _ ht => ht.2.2.2
  obtain ⟨hUi, hVi⟩ := integrable_cutoff_contractions P hB ε A χ hχ L x T grad Dx
    hTm hgrad hDx.2.1.aestronglyMeasurable G hG hbound
  let K := Real.sqrt 5 * ‖φ.slopeTest ε 0‖
  have hswap : (∫ M, ∫ t, U (t, M) ∂ν ∂P) = ∫ M, ∫ t, V (t, M) ∂ν ∂P := by
    rw [← integral_integral_swap (f := fun t M => U (t, M)) hUi,
      ← integral_integral_swap (f := fun t M => V (t, M)) hVi]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    simp only [U, V, integral_const_mul]
    rw [ht.2.2.1]
  have hDxq := GaussianSobolev.derivative_unique_provider P W hW _ _ _ hDx
    (cutoff_free_energy_gradient P hB W hW ε hEnv A χ hχ L x).2
  have hprimal (M : PolynomialModel β φ.toFun) :
      T M * (∫ t, velocity M.val ε x t ∂q M) = ∫ t, U (t, M) ∂ν := by
    change T M * (∫ t, velocity M.val ε x t ∂smoothQ (scaledSmoothCutoff M ε A χ hχ L) x) = _
    rw [(smoothQ_compact_integral M ε A χ hχ L x _ (smoothQ_probability_provider _ _).2.2.2.2.2).2]
    simp only [smul_eq_mul, ← integral_const_mul, U, d, ρ]
    congr 1
    ext t
    ring
  have hgi (M : PolynomialModel β φ.toFun) : Integrable (fun t => inner ℝ (grad M) (spatialTest φ ε x t)) (q M) := by
    have : IsProbabilityMeasure (q M) := (smoothQ_probability_provider _ _).2.2.2.1
    exact (integrable_const (‖grad M‖ * K)).mono'
      (continuous_const.inner (loading_bounds_provider φ ε x).2.1).aestronglyMeasurable
      (Eventually.of_forall fun t => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((loading_bounds_provider φ ε x).2.2.2 t).2 (norm_nonneg _)))
  have hdual : ∀ᵐ M ∂P, (∫ t, V (t, M) ∂ν) =
      ∫ t, inner ℝ (grad M) (spatialTest φ ε x t) ∂q M := by
    filter_upwards [hDxq] with M hM
    have : IsProbabilityMeasure (q M) := (smoothQ_probability_provider _ _).2.2.2.1
    have hc := centered_energy_spatial_cancellation ε (q M) x (energyTest_integrable_smoothQ _ _)
    calc
      _ = ∫ t, inner ℝ (grad M) (spatialTest φ ε x t) +
          (T M * β.val) * inner ℝ (energyTest φ ε x 0 t - ∫ s, energyTest φ ε x 0 s ∂q M)
            (spatialTest φ ε x t) ∂q M := by
        have hcomb := (hgi M).add (hc.1.const_mul (T M * β.val))
        simp only [Pi.add_def] at hcomb
        rw [(smoothQ_compact_integral M ε A χ hχ L x _ hcomb).2]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          dsimp only [V, DG]
          rw [hM, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
          change _ = (d t * ρ t M) * _
          change d t * (ρ t M * inner ℝ (grad M) (spatialTest φ ε x t) +
            T M * (β.val * ρ t M * inner ℝ
              (energyTest φ ε x 0 t - ∫ s, energyTest φ ε x 0 s ∂q M)
              (spatialTest φ ε x t))) = _
          ring
      _ = _ := by rw [integral_add (hgi M) (hc.1.const_mul _), integral_const_mul, hc.2, mul_zero, add_zero]
  have hli : Integrable (fun M => T M * (∫ t, velocity M.val ε x t ∂q M)) P :=
    hUi.integral_prod_right.congr (Eventually.of_forall fun M => (hprimal M).symm)
  have hri : Integrable (fun M => ∫ t, inner ℝ (grad M) (spatialTest φ ε x t) ∂q M) P :=
    hVi.integral_prod_right.congr hdual
  exact ⟨D, hD, fun M => ⟨(smoothQ_probability_provider _ _).2.2.2.2.2, hgi M⟩,
    hli, hri, (integral_congr_ae (Eventually.of_forall hprimal)).trans
    (hswap.trans (integral_congr_ae hdual))⟩

/-- Bounded replica pairings are integrable jointly and in each iterated
integral; pinned ZH-E6 (20), (24), (37). -/
theorem pairing_integrability (φ : RealMollifier) (ε : PositiveReal)
    (qy qx : Measure ℝ) [IsProbabilityMeasure qy] [IsProbabilityMeasure qx] (k : Fin 2) (x y : ℝ) :
    Integrable (pairingIntegrand (psi φ ε) k x y) (qy.prod qx) ∧
    (∀ t, Integrable (fun s => pairingIntegrand (psi φ ε) k x y (s, t)) qy) ∧
    Integrable (fun t => ∫ s, pairingIntegrand (psi φ ε) k x y (s, t) ∂qy) qx := by
  have hi := (integrable_const (μ := qy.prod qx) (3 : ℝ)).mono'
    (continuous_pairingIntegrand φ ε k x y).aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using pairingIntegrand_abs_le_three φ ε k x y p)
  refine ⟨hi, fun t => ?_, hi.integral_prod_right⟩
  exact (integrable_const (3 : ℝ)).mono'
    ((continuous_pairingIntegrand φ ε k x y).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using pairingIntegrand_abs_le_three φ ε k x y (s, t))

/-- The integrated common-cutoff contractions are the printed replica pairings;
pinned ZH-E6 (24)–(25). -/
theorem common_cutoff_pairing_ibp {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (hξ : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.slopeTest ε r)) M = noise M.val ε i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
    let q := fun (M : PolynomialModel β φ.toFun) a => smoothQ (scaledSmoothCutoff M ε A χ hχ L) a
    let qy := fun M j => if k j = 0 then q M (y j) else Measure.dirac 0
    (∀ M, Integrable (velocity M.val ε x) (q M x) ∧ ∀ j,
      (∀ t, Integrable (fun s => pairingIntegrand (psi φ ε) (k j) x (y j) (s, t)) (qy M j)) ∧
      Integrable (fun t => ∫ s, pairingIntegrand (psi φ ε) (k j) x (y j) (s, t) ∂qy M j) (q M x)) ∧
    Integrable (fun M => test.val (fun j => f j M) * (∫ t, velocity M.val ε x t ∂q M x)) P ∧
    Integrable (fun M => ∑ j, testPartial test j (fun i => f i M) *
      (∫ t, (∫ s, pairingIntegrand (psi φ ε) (k j) x (y j) (s, t) ∂qy M j) ∂q M x)) P ∧
    (∫ M, test.val (fun j => f j M) * (∫ t, velocity M.val ε x t ∂q M x) ∂P) =
      ∫ M, ∑ j, testPartial test j (fun i => f i M) *
        (∫ t, (∫ s, pairingIntegrand (psi φ ε) (k j) x (y j) (s, t) ∂qy M j) ∂q M x) ∂P := by
  classical
  let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
  let q := fun (M : PolynomialModel β φ.toFun) a => smoothQ (scaledSmoothCutoff M ε A χ hχ L) a
  let qy := fun M j => if k j = 0 then q M (y j) else Measure.dirac 0
  obtain ⟨D, hD, hinner, hli, hri, he⟩ := common_cutoff_integrated_ibp P hB W hW ε hEnv hξ A χ hχ L y k test x
  have hrep : ∀ᵐ M ∂P, ∀ j, D j M = if k j = 0 then
      ∫ s, energyTest φ ε (y j) 0 s ∂q M (y j) else energyTest φ ε (y j) (k j) 0 :=
    ae_all_iff.mpr fun j => GaussianSobolev.derivative_unique_provider P W hW _ _ _ (hD j)
      (cutoff_level_free_energy_gradient P hB W hW ε hEnv A χ hχ L (y j) (k j)).2
  have hpair : ∀ᵐ M ∂P,
      (∫ t, inner ℝ (∑ j, testPartial test j (fun i => f i M) • D j M) (spatialTest φ ε x t) ∂q M x) =
      ∑ j, testPartial test j (fun i => f i M) *
        (∫ t, (∫ s, pairingIntegrand (psi φ ε) (k j) x (y j) (s, t) ∂qy M j) ∂q M x) := by
    filter_upwards [hrep] with M hM
    have : IsProbabilityMeasure (q M x) := (smoothQ_probability_provider _ _).2.2.2.1
    have hi (j : Fin m) : Integrable (fun t =>
        testPartial test j (fun i => f i M) * inner ℝ (D j M) (spatialTest φ ε x t)) (q M x) := by
      apply Integrable.const_mul
      apply (integrable_const (‖D j M‖ * (Real.sqrt 5 * ‖φ.slopeTest ε 0‖))).mono'
        (continuous_const.inner (loading_bounds_provider φ ε x).2.1).aestronglyMeasurable
      exact Eventually.of_forall fun t => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((loading_bounds_provider φ ε x).2.2.2 t).2 (norm_nonneg _))
    simp_rw [sum_inner, real_inner_smul_left]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      rw [hM j]
      by_cases hk : k j = 0
      · simp only [qy, ite_eq_left hk]
        rw [hk]
        exact (average_energy_pairing φ ε (q M (y j)) x (y j) t 0
          (energyTest_integrable_smoothQ _ _) (Eventually.of_forall fun _ h => by omega)).2
      · simp only [qy, ite_eq_right hk]
        rw [integral_dirac]
        exact pairing_provider φ ε x (y j) 0 t (k j) (fun _ => rfl)
  refine ⟨fun M => ⟨(hinner M).1, fun j => ?_⟩, hli, hri.congr hpair, he.trans (integral_congr_ae hpair)⟩
  have : IsProbabilityMeasure (q M x) := (smoothQ_probability_provider _ _).2.2.2.1
  have : IsProbabilityMeasure (qy M j) := by
    dsimp only [qy]; split_ifs
    · exact (smoothQ_probability_provider _ _).2.2.2.1
    · infer_instance
  exact (pairing_integrability φ ε (qy M j) (q M x) (k j) x (y j)).2

/-- The uncut normalized density is a probability density on the fixed
reference law; Z, `eq:Q`, pinned ZH-E6 (36). -/
theorem uncut_density_probability {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (ε : ℝ≥0) (a : ℝ) (k : Fin 2) :
    is_probability_density (reference β k) (density M ε a k fullCutoff (zeroTilt β)) := by
  have hz := (partition_pos_provider M ε a k fullCutoff (zeroTilt β)).2
  refine ⟨fun t => div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
    (weight_nonneg β _ a k fullCutoff (zeroTilt β) t)) hz.le,
    (truncatedQ_probability_provider M ε a k fullCutoff (zeroTilt β)).1, ?_⟩
  simp only [density, integral_div, integral_const_mul]
  exact div_self hz.ne'

/-- The full endpoint density is jointly measurable in the input model and
endpoint; Z, `eq:Q`, pinned ZH-E6 (36)–(38). -/
theorem measurable_uncut_density {β : PositiveReal} {φ : RealMollifier}
    (ε : ℝ≥0) (a : ℝ) (k : Fin 2) :
    Measurable (fun z : Model β φ.toFun × ℝ => density z.1 ε a k fullCutoff (zeroTilt β) z.2) := by
  have he (i : Fin 2) := measurable_environment (β := β) (φ := φ) ε i
  have hH : Measurable (fun z : Model β φ.toFun × ℝ => hamiltonian (environment z.1 ε) a k z.2) := by
    unfold hamiltonian
    by_cases hk : k = 0
    · simp only [ite_eq_left hk]
      exact ((he 1).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).add
        (((he 0).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
          ((he 0).comp (measurable_fst.prodMk measurable_const)))
    · simp only [ite_eq_right hk, add_zero]
      exact (he 1).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hZ : Measurable (fun z : Model β φ.toFun × ℝ => Z z.1 ε a k) :=
    (measurable_Z (β := β) (φ := φ) ε k).comp (measurable_fst.prodMk measurable_const)
  simpa only [density, weight, fullCutoff, zeroTilt, zero_mul, zero_add,
    ENNReal.ofReal_lt_top, ite_true, mul_one, Z, Pi.mul_def, Pi.div_def] using
    (measurable_const.mul (measurable_const.mul hH).exp).div hZ

end KPZHorizon.Zhang
