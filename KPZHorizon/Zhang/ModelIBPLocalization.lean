module

public import KPZHorizon.Zhang.ModelIBPLocalizationAux

@[expose] public section

/-!
# Common terminal cutoffs for the Zhang integration by parts calculation

The same absolute terminal cutoff is used for every marked polymer;
pinned ZH-E6 §7.5–10, equations (15)–(25) and (35)–(38).
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open GaussianAnalysis.OneJumpLocalization
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The scaled terminal cutoff on its proved integral domain;
pinned ZH-E6 (6)–(9). -/
noncomputable def scaledSmoothCutoff {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A) :
    SmoothCutoff M.val ε A :=
  ⟨scaledCutoff χ L, (scaled_cutoff_properties_provider A χ hχ).1 L,
    smooth_cutoff_domain_of_polynomial_provider (realMollifier_is_mollifier φ) M ε A _
      ((scaled_cutoff_properties_provider A χ hχ).1 L)⟩

/-- The envelope supplies every fixed polynomial times linear exponential
second moment; pinned ZH-E6 (3), (13)–(17). -/
theorem polynomial_exponential_envelope_memLp_two {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    MemLp (fun M => (1 + envelope M) ^ n * Real.exp (c * envelope M)) 2 P := by
  have hm : Measurable (fun M : PolynomialModel β φ.toFun => envelope M) :=
    (measurable_polynomialEnvelope.comp measurable_subtype_coe).ennreal_toReal
  apply (memLp_two_iff_integrable_sq
    ((measurable_const.add hm).pow_const n |>.mul (measurable_const.mul hm).exp).aestronglyMeasurable).mpr
  have hi := envelope_moments_provider P hB (2 * n) (2 * c) (by positivity) (by positivity)
  convert hi using 1
  funext M
  change ((1 + envelope M) ^ n * Real.exp (c * envelope M)) ^ 2 = _
  rw [show (2 : ℝ) * n = ((n * 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
  congr 1
  congr 1
  ring

/-- The continuous convolution Hamiltonian represents its isonormal energy
coordinate; pinned ZH-E6 (12). -/
theorem hamiltonian_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun))
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (a t : ℝ) :
    GaussianSobolev.has_malliavin_derivative P W
      (fun M => hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t)
      (fun _ => energyTest φ ε a 0 t) := by
  let u : OneLevelNoise := PiLp.single 2 0 (φ.intervalTest ε (a + t))
  let v : OneLevelNoise := PiLp.single 2 0 (φ.intervalTest ε a)
  let w : OneLevelNoise := PiLp.single 2 1 (φ.intervalTest ε (a + t))
  have hk : energyTest φ ε a 0 t = (u - v) + w := by
    change PiLp.single 2 0 (_ - _) + _ = _
    rw [PiLp.single_sub]
  have hrep : W (energyTest φ ε a 0 t) =ᵐ[P]
      fun M => hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t := by
    have hsum := hW.2.2.2.1 1 1 (u - v) w
    have hsub := hW.2.2.2.1 1 (-1) u v
    simp only [one_smul, neg_one_smul, one_mul, neg_one_mul, ← sub_eq_add_neg] at hsum hsub
    filter_upwards [hsum, hsub, hEnv 0 (a + t), hEnv 0 a, hEnv 1 (a + t)] with M h₁ h₂ h₃ h₄ h₅
    rw [hk, h₁, h₂]
    change W u M - W v M + W w M = _
    rw [h₃, h₄, h₅]
    simp only [hamiltonian, ite_true]
    ring
  exact GaussianSobolev.has_derivative_congr
    (GaussianSobolev.isonormal_coordinate_provider P W hW _) hrep EventuallyEq.rfl

/-- The common absolute cutoff makes the free energy a Gaussian Sobolev
function, with its normalized energy average as derivative;
pinned ZH-E6 (15). -/
theorem cutoff_free_energy_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) :
    let ν := volume.restrict (Ioc (0 : ℝ) (2 * L.val + A))
    let cut := fun M : PolynomialModel β φ.toFun => scaledSmoothCutoff M ε A χ hχ L
    ∃ K : ℝ, 0 < K ∧ ∃ D : PolynomialModel β φ.toFun → OneLevelNoise,
      GaussianSobolev.has_malliavin_derivative P W (fun M => smoothF (cut M) a) D ∧
      (∀ M, ‖D M‖ ≤ K) ∧ ∀ M,
        Integrable (fun t => smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t •
          energyTest φ ε a 0 t) ν ∧
        D M = (smoothZ (cut M) a (zeroTilt β))⁻¹ •
          ∫ t, smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t •
            energyTest φ ε a 0 t ∂ν := by
  let T : ℝ := 2 * L.val + A
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let cut := fun M : PolynomialModel β φ.toFun => scaledSmoothCutoff M ε A χ hχ L
  let κ := fun t => scaledCutoff χ L (a + t)
  let H₀ := fun t (M : PolynomialModel β φ.toFun) =>
    hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t
  let e := fun t M => Real.exp (β.val * (H₀ t M - t))
  let Z₀ := fun M => smoothZ (cut M) a (zeroTilt β)
  have hL : 0 < L.val := (add_pos_of_nonneg_of_pos A.coe_nonneg zero_lt_one).trans L.property
  have hT : 0 < T := by dsimp only [T]; positivity
  let K := |(a : ℝ)| + 2 * T + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hk : Continuous (energyTest φ ε a 0) := (loading_bounds_provider φ ε a).1
  have hkb : ∀ᵐ t ∂ν, ‖energyTest φ ε a 0 t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := (loading_bounds_provider φ ε a).2.2.1 t ht.1.le
    have hr : 0 ≤ |(a : ℝ)| + 2 * T := by positivity
    have hn := norm_nonneg (energyTest φ ε a 0 t)
    dsimp only [K]
    nlinarith only [hb, ht.2, hr, hn, sq_nonneg (|(a : ℝ)| + 2 * T)]
  obtain ⟨C, hC, hg⟩ := hamiltonian_velocity_growth (β := β) (realMollifier_is_mollifier φ) ε A
  let c := β.val * C * (1 + T ^ (3 / 4 : ℝ))
  have hc : 0 < c := mul_pos (mul_pos β.property hC)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hT.le _))
  let G := fun M : PolynomialModel β φ.toFun => Real.exp (c * envelope M)
  have hG : MemLp G 2 P := by
    simpa only [pow_zero, one_mul] using polynomial_exponential_envelope_memLp_two P hB 0 c hc.le
  have heb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (M : PolynomialModel β φ.toFun) :
      Real.exp (β.val * H₀ t M) ≤ G M := by
    have hh := hg M a t ht.1.le
    have hp := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hp 1)
      (mul_nonneg hC.le (show 0 ≤ envelope M from ENNReal.toReal_nonneg))
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    have hh' : H₀ t M ≤ C * envelope M * (1 + T ^ (3 / 4 : ℝ)) := by
      have hh0 : |H₀ t M| ≤ C * envelope M * (1 + t ^ (3 / 4 : ℝ)) := by
        change |hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t| ≤ _
        linarith only [hh,
        abs_nonneg (velocity M.val ε a t), abs_nonneg (noise M.val ε 0 a),
        abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 1 a)]
      exact (le_abs_self _).trans (hh0.trans (by linarith only [hm]))
    have hmul := mul_le_mul_of_nonneg_left hh' β.property.le
    nlinarith only [hmul]
  have he : ∀ᵐ t ∂ν, GaussianSobolev.has_malliavin_derivative P W (e t)
      (fun M => (β.val * e t M) • energyTest φ ε a 0 t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hH := hamiltonian_sobolev P W hW ε hEnv a t
    have hβH := sobolev_const_mul P W hW hH β.val
    have hexp : MemLp (fun M => Real.exp (β.val * H₀ t M)) 2 P :=
      hG.mono' (Real.continuous_exp.comp_aestronglyMeasurable hβH.1.aestronglyMeasurable)
        (Eventually.of_forall fun M => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact heb t ht M)
    have hgrad : MemLp (fun M => Real.exp (β.val * H₀ t M) • (β.val • energyTest φ ε a 0 t)) 2 P :=
      hexp.smul (r := 2) (memLp_const (β.val • energyTest φ ε a 0 t) (p := ∞))
    have hsob := GaussianSobolev.exponential_provider P W hW _ _ hβH hexp hgrad
    have hs := sobolev_const_mul P W hW hsob (Real.exp (-β.val * t))
    have heq (M : PolynomialModel β φ.toFun) :
        Real.exp (-β.val * t) * Real.exp (β.val * H₀ t M) = e t M := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply GaussianSobolev.has_derivative_congr hs (Eventually.of_forall heq)
    apply Eventually.of_forall
    intro M
    dsimp only
    simp only [smul_smul]
    congr 1
    rw [← heq]
    ring
  have hem : Measurable (fun z : ℝ × PolynomialModel β φ.toFun => e z.1 z.2) := by
    have hm := (measurable_smoothWeight_fixed (β := β) (realMollifier_is_mollifier φ) ε (fun _ => 1)
      measurable_const a (zeroTilt β)).comp measurable_swap
    simpa only [smoothWeight, zeroTilt, zero_mul, zero_add, one_mul, H₀, e,
      Function.comp_def, Prod.fst_swap, Prod.snd_swap] using hm
  have hκ : Measurable κ := ((scaled_cutoff_properties_provider A χ hχ).1 L).1.continuous.measurable.comp
    (measurable_const.add measurable_id)
  have hκb (t : ℝ) : 0 ≤ κ t ∧ κ t ≤ 1 := ((scaled_cutoff_properties_provider A χ hχ).1 L).2.1 _
  have hzero (t : ℝ) (ht : t ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) T) : κ t = 0 := by
    have hlarge : 2 * L.val ≤ a + t := by
      have htT : T < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
      have ha := a.property.1
      dsimp only [T] at htT
      linarith only [htT, ha]
    apply hχ.2.2.2.2.1
    rw [abs_of_nonneg (div_nonneg (by linarith only [hlarge, hL]) hL.le), le_div_iff₀ hL]
    exact hlarge
  have hw (t : ℝ) (M : PolynomialModel β φ.toFun) : κ t * e t M =
      smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t := by
    simp only [κ, e, H₀, smoothWeight, zeroTilt, zero_mul, zero_add]
  have hei (M : PolynomialModel β φ.toFun) : Integrable (fun t => κ t * e t M) ν := by
    simp_rw [hw]
    exact ((cut M).property.2 a (zeroTilt β)).1.mono_set (fun _ ht => ht.1)
  have hZ (M : PolynomialModel β φ.toFun) : Z₀ M = ∫ t, κ t * e t M ∂ν := by
    change (∫ t in Ioi 0, smoothWeight M.val ε (scaledCutoff χ L) a (zeroTilt β) t) = _
    simp_rw [← hw]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ ht => ht.1)
      (fun t ht => by rw [hzero t ht, zero_mul])
  have hzpos (M : PolynomialModel β φ.toFun) : 0 < Z₀ M :=
    ((cut M).property.2 a (zeroTilt β)).2.2.2.2
  have hZmeas : Measurable Z₀ := by
    have hm := (measurable_smoothWeight_fixed (β := β) (realMollifier_is_mollifier φ) ε (scaledCutoff χ L)
      (((scaled_cutoff_properties_provider A χ hχ).1 L).1.continuous.measurable) a (zeroTilt β))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨C₁, hC₁, hlog⟩ := smooth_log_endpoint_bounds_provider (β := β) (realMollifier_is_mollifier φ) ε A
  have hl : MemLp (fun M => Real.log (Z₀ M)) 2 P := by
    have hp : MemLp (fun M : PolynomialModel β φ.toFun => (1 + envelope M) ^ 4) 2 P := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using
        polynomial_exponential_envelope_memLp_two P hB 4 0 le_rfl
    apply (hp.const_mul (2 * C₁)).mono' hZmeas.log.aestronglyMeasurable
    apply Eventually.of_forall
    intro M
    rw [Real.norm_eq_abs]
    have hb := (hlog M (cut M) a).2
    have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
    have h1 : (1 : ℝ) ≤ (1 + envelope M) ^ 4 := one_le_pow₀ (by linarith only [hE])
    have h4 : envelope M ^ 4 ≤ (1 + envelope M) ^ 4 := pow_le_pow_left₀ hE (by linarith) 4
    have he := mul_le_mul_of_nonneg_left (add_le_add h1 h4) hC₁.le
    have hEnd : 0 ≤ smoothEndpoint (cut M) a := by
      apply integral_nonneg_of_ae
      exact (ae_smoothQ_pos (cut M) a).mono fun _ h => h.le
    nlinarith only [hb, he, hEnd,
      abs_nonneg (Real.log (smoothZ (cut M) a (halfTilt β))), abs_nonneg (smoothF (cut M) a)]
  have hbound : ∀ᵐ z : ℝ × PolynomialModel β φ.toFun ∂ν.prod P, e z.1 z.2 ≤ G z.2 := by
    have ht : ∀ᵐ z : ℝ × PolynomialModel β φ.toFun ∂ν.prod P, z.1 ∈ Ioc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with z hz
    exact (Real.exp_le_exp.mpr (show β.val * (H₀ z.1 z.2 - z.1) ≤ β.val * H₀ z.1 z.2 by
      nlinarith only [β.property, hz.1])).trans
      (heb z.1 hz z.2)
  obtain ⟨hF, hD⟩ := normalized_log_mixture_sobolev P W hW ν β.val K β.property hK.le e
    (energyTest φ ε a 0) κ hκ hκb hk.aestronglyMeasurable hkb he
    hem.aestronglyMeasurable (fun _ _ => Real.exp_nonneg _) hei Z₀ hZ hzpos G hG hbound hl
  refine ⟨K, hK, _, hF, fun M => (hD M).2, fun M => ?_⟩
  constructor
  · simpa only [hw] using (hD M).1
  · simp_rw [hw]
    rfl

/-- Supported energies divided by their cutoff normalizer have a common
linear exponential envelope; pinned ZH-E6 (13)–(14). -/
theorem cutoff_normalized_exponential_bound {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (M : PolynomialModel β φ.toFun) (a : Icc (-(A : ℝ)) A)
        (t : ℝ), t ∈ Ioc (0 : ℝ) (2 * L.val + A) →
        Real.exp (β.val * (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t -
          smoothF (scaledSmoothCutoff M ε A χ hχ L) a)) ≤ C * Real.exp (c * envelope M) := by
  obtain ⟨D, hD, hg⟩ := hamiltonian_velocity_growth (β := β) (realMollifier_is_mollifier φ) ε A
  obtain ⟨B, hB, hlo⟩ := smoothZ_polynomial_lower (β := β) (realMollifier_is_mollifier φ) ε A
  let T : ℝ := 2 * L.val + A
  have hL : 0 < L.val := (add_pos_of_nonneg_of_pos A.coe_nonneg zero_lt_one).trans L.property
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  let c := β.val * D * (1 + T ^ (3 / 4 : ℝ)) + B
  have hc : 0 < c := add_pos
    (mul_pos (mul_pos β.property hD) (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hT _))) hB
  refine ⟨Real.exp B, c, Real.exp_pos _, hc, fun M a t ht => ?_⟩
  let cut := scaledSmoothCutoff M ε A χ hχ L
  have hZpos := (cut.property.2 a (zeroTilt β)).2.2.2.2
  have hlog : -B * (1 + envelope M) ≤ Real.log (smoothZ cut a (zeroTilt β)) :=
    (Real.le_log_iff_exp_le hZpos).mpr (hlo M cut a (zeroTilt β))
  have hH := hg M a t ht.1.le
  have hp := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hp 1)
    (mul_nonneg hD.le (show 0 ≤ envelope M from ENNReal.toReal_nonneg))
  have hh : hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t ≤
      D * envelope M * (1 + T ^ (3 / 4 : ℝ)) := by
    have ha := le_abs_self (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t)
    linarith only [hH, ha, hm, abs_nonneg (velocity M.val ε a t),
      abs_nonneg (noise M.val ε 0 a), abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 1 a)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change β.val * (_ - β.val⁻¹ * Real.log (smoothZ cut a (zeroTilt β))) ≤ _
  rw [mul_sub, ← mul_assoc β.val β.val⁻¹, mul_inv_cancel₀ β.property.ne', one_mul]
  have hmul := mul_le_mul_of_nonneg_left hh β.property.le
  dsimp only [c]
  nlinarith only [hmul, hlog]

/-- The normalized cutoff density has its centered energy derivative in the
Gaussian Sobolev graph; pinned ZH-E6 (16). -/
theorem cutoff_density_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) (D : PolynomialModel β φ.toFun → OneLevelNoise)
    (hF : GaussianSobolev.has_malliavin_derivative P W
      (fun M => smoothF (scaledSmoothCutoff M ε A χ hχ L) a) D)
    (K : ℝ) (hD : ∀ M, ‖D M‖ ≤ K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2 * L.val + A)),
      GaussianSobolev.has_malliavin_derivative P W
        (fun M => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) a t)
        (fun M => (β.val * smoothDensity (scaledSmoothCutoff M ε A χ hχ L) a t) •
          (energyTest φ ε a 0 t - D M)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := cutoff_normalized_exponential_bound (β := β) ε A χ hχ L
  have hG : MemLp (fun M : PolynomialModel β φ.toFun => C * Real.exp (c * envelope M)) 2 P := by
    simpa only [pow_zero, one_mul] using
      (polynomial_exponential_envelope_memLp_two P hB 0 c hc.le).const_mul C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let cut := fun M : PolynomialModel β φ.toFun => scaledSmoothCutoff M ε A χ hχ L
  let H₀ := fun M : PolynomialModel β φ.toFun => hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t
  have hH := hamiltonian_sobolev P W hW ε hEnv a t
  have hY := sobolev_const_mul P W hW (sobolev_sub P W hW hH hF) β.val
  have he : MemLp (fun M => Real.exp (β.val * (H₀ M - smoothF (cut M) a))) 2 P :=
    hG.mono' (Real.continuous_exp.comp_aestronglyMeasurable hY.1.aestronglyMeasurable)
      (Eventually.of_forall fun M => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hb M a t ht)
  have hs := normalized_density_sobolev P W hW β.val
    (scaledCutoff χ L (a + t) / β.val) (max ‖energyTest φ ε a 0 t‖ K) β.property
    (energyTest φ ε a 0 t) hH hF (le_max_left _ _)
    (Eventually.of_forall fun M => (hD M).trans (le_max_right _ _)) he
  have hρ (M : PolynomialModel β φ.toFun) :
      scaledCutoff χ L (a + t) / β.val * Real.exp (β.val * (H₀ M - smoothF (cut M) a)) =
        smoothDensity (cut M) a t := by
    exact (smoothDensity_eq_exponential (cut M) a t).symm
  apply GaussianSobolev.has_derivative_congr hs (Eventually.of_forall hρ)
  exact Eventually.of_forall fun M => by dsimp only; rw [hρ]

/-- The marked free energy with the common terminal cutoff at level zero;
terminal-level free energies keep their original pinned value. Pinned ZH-E6 (11). -/
noncomputable def cutoffLevelFreeEnergy {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    (a : Icc (-(A : ℝ)) A) (k : Fin 2) : ℝ :=
  if k = 0 then smoothF (scaledSmoothCutoff M ε A χ hχ L) a
  else environment M.val ⟨ε.val, ε.property.le⟩ 1 a

/-- The bounded-gradient test of the common-cutoff vector is in the Sobolev
graph, with the displayed chain rule and polynomial growth;
pinned ZH-E6 (11), (15), and the calculation before (17). -/
theorem common_cutoff_test_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) :
    let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
    ∃ D : Fin m → PolynomialModel β φ.toFun → OneLevelNoise,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W (f j) (D j)) ∧
      GaussianSobolev.has_malliavin_derivative P W (fun M => test.val (fun j => f j M))
        (fun M => ∑ j, testPartial test j (fun i => f i M) • D j M) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M,
        |test.val (fun j => f j M)| + ‖∑ j, testPartial test j (fun i => f i M) • D j M‖ ≤
          C * (1 + envelope M) ^ 4 := by
  let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
  have hcoord (j : Fin m) : ∃ K : ℝ, 0 < K ∧
      ∃ D : PolynomialModel β φ.toFun → OneLevelNoise,
        GaussianSobolev.has_malliavin_derivative P W (f j) D ∧ ∀ M, ‖D M‖ ≤ K := by
    by_cases hk : k j = 0
    · obtain ⟨K, hK, D, hD, hb, _⟩ := cutoff_free_energy_sobolev P hB W hW ε hEnv A χ hχ L (y j)
      refine ⟨K, hK, D, ?_, hb⟩
      simpa only [f, cutoffLevelFreeEnergy, ite_eq_left hk] using hD
    · let d : OneLevelNoise := PiLp.single 2 1 (φ.intervalTest ε (y j))
      have hd := GaussianSobolev.has_derivative_congr
        (GaussianSobolev.isonormal_coordinate_provider P W hW d) (hEnv 1 (y j)) EventuallyEq.rfl
      refine ⟨‖d‖ + 1, by positivity, fun _ => d, ?_, fun _ => le_add_of_nonneg_right zero_le_one⟩
      simpa only [f, cutoffLevelFreeEnergy, ite_eq_right hk] using hd
  choose K hK D hD hDb using hcoord
  have hchain := GaussianSobolev.chain_provider P W hW f D hD test
  obtain ⟨B₀, hB₀⟩ := test.property.2
  let B : ℝ≥0 := ⟨max B₀ 0, le_max_right _ _⟩
  have htest (u : Fin m → ℝ) : ‖fderiv ℝ test.val u‖ ≤ B := (hB₀ u).trans (le_max_left _ _)
  have hpart (j : Fin m) (u : Fin m → ℝ) : |testPartial test j u| ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ test.val u‖ * ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using htest u
  let CD : ℝ := B * ∑ j, K j
  have hCD : 0 ≤ CD := mul_nonneg B.coe_nonneg (Finset.sum_nonneg fun j _ => (hK j).le)
  have hgrad (M : PolynomialModel β φ.toFun) :
      ‖∑ j, testPartial test j (fun i => f i M) • D j M‖ ≤ CD := by
    apply (norm_sum_le _ _).trans
    change _ ≤ (B : ℝ) * ∑ j, K j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hpart j _) (hDb j M) (norm_nonneg _) B.coe_nonneg
  obtain ⟨C₀, hC₀, hlog⟩ := smooth_log_endpoint_bounds_provider (β := β) (realMollifier_is_mollifier φ) ε A
  obtain ⟨D₀, hD₀, henv⟩ := hamiltonian_velocity_growth (β := β) (realMollifier_is_mollifier φ) ε A
  let C₁ := C₀ + D₀ + 1
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hfbound (j : Fin m) (M : PolynomialModel β φ.toFun) : |f j M| ≤ C₁ * (1 + envelope M ^ 4) := by
    have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
    have hE4 : envelope M ≤ envelope M ^ 4 := le_self_pow₀ (one_le_envelope M) (by decide)
    have hC₀₁ : C₀ ≤ C₁ := by dsimp only [C₁]; linarith only [hD₀]
    have hD₀₁ : D₀ ≤ C₁ := by dsimp only [C₁]; linarith only [hC₀]
    by_cases hk : k j = 0
    · simp only [f, cutoffLevelFreeEnergy, ite_eq_left hk]
      have hb := (hlog M (scaledSmoothCutoff M ε A χ hχ L) (y j)).2
      have hEnd : 0 ≤ smoothEndpoint (scaledSmoothCutoff M ε A χ hχ L) (y j) :=
        integral_nonneg_of_ae ((ae_smoothQ_pos _ _).mono fun _ h => h.le)
      have hh : |smoothF (scaledSmoothCutoff M ε A χ hχ L) (y j)| ≤ C₀ * (1 + envelope M ^ 4) := by
        linarith only [hb, hEnd,
          abs_nonneg (Real.log (smoothZ (scaledSmoothCutoff M ε A χ hχ L) (y j) (zeroTilt β))),
          abs_nonneg (Real.log (smoothZ (scaledSmoothCutoff M ε A χ hχ L) (y j) (halfTilt β)))]
      exact hh.trans (mul_le_mul_of_nonneg_right hC₀₁ (by positivity))
    · simp only [f, cutoffLevelFreeEnergy, ite_eq_right hk]
      have hb := henv M (y j) 0 le_rfl
      rw [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), add_zero, mul_one] at hb
      have henvbound : |environment M.val ⟨ε.val, ε.property.le⟩ 1 (y j)| ≤ D₀ * envelope M := by
        linarith only [hb, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) (y j) 0 0),
          abs_nonneg (velocity M.val ε (y j) 0), abs_nonneg (noise M.val ε 0 (y j))]
      exact henvbound.trans ((mul_le_mul_of_nonneg_left (hE4.trans (le_add_of_nonneg_left zero_le_one)) hD₀.le).trans
        (mul_le_mul_of_nonneg_right hD₀₁ (by positivity)))
  have hLip : LipschitzWith B test.val := lipschitzWith_of_nnnorm_fderiv_le
    (test.property.1.differentiable one_ne_zero) (fun u => by exact_mod_cast htest u)
  let C := 2 * B * C₁ + |test.val 0| + CD + 1
  refine ⟨D, hD, hchain, C, by dsimp only [C]; positivity, fun M => ?_⟩
  have hv : ‖(fun j => f j M)‖ ≤ C₁ * (1 + envelope M ^ 4) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      simpa only [Real.norm_eq_abs] using hfbound j M
  have ht := hLip.norm_sub_le (fun j => f j M) 0
  have ha := norm_sub_norm_le (test.val (fun j => f j M)) (test.val 0)
  have htv : |test.val (fun j => f j M)| ≤ B * C₁ * (1 + envelope M ^ 4) + |test.val 0| := by
    simp only [sub_zero, Real.norm_eq_abs] at ht ha
    have hh := mul_le_mul_of_nonneg_left hv B.coe_nonneg
    linarith only [ht, ha, hh]
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have h1 : (1 : ℝ) ≤ (1 + envelope M) ^ 4 := one_le_pow₀ (by linarith only [hE])
  have h4 : envelope M ^ 4 ≤ (1 + envelope M) ^ 4 := pow_le_pow_left₀ hE (by linarith) 4
  have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h4) (mul_nonneg B.coe_nonneg hC₁.le)
  have hh' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |test.val 0| + CD + 1)
  dsimp only [C]
  nlinarith only [htv, hgrad M, hh, hh']

/-- The actual common-cutoff test times the normalized density belongs to the
Gaussian IBP domain with one endpoint-independent second-moment majorant;
pinned ZH-E6 (17). -/
theorem common_cutoff_product_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hEnv : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.intervalTest ε r)) M =
      environment M.val ⟨ε.val, ε.property.le⟩ i r)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) (L : CutoffScale A)
    {m : ℕ} (y : Fin m → Icc (-(A : ℝ)) A) (k : Fin m → Fin 2)
    (test : BoundedGradientTest m) (x : Icc (-(A : ℝ)) A) :
    let f := fun j (M : PolynomialModel β φ.toFun) => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)
    let T := fun M => test.val (fun j => f j M)
    let ρ := fun t (M : PolynomialModel β φ.toFun) => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t
    ∃ D : Fin m → PolynomialModel β φ.toFun → OneLevelNoise,
      ∃ Dx : PolynomialModel β φ.toFun → OneLevelNoise,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W (f j) (D j)) ∧
      GaussianSobolev.has_malliavin_derivative P W
        (fun M => smoothF (scaledSmoothCutoff M ε A χ hχ L) x) Dx ∧
      ∃ G : PolynomialModel β φ.toFun → ℝ, MemLp G 2 P ∧
        ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2 * L.val + A)),
          let DG := fun M => ρ t M • (∑ j, testPartial test j (fun i => f i M) • D j M) +
            T M • ((β.val * ρ t M) • (energyTest φ ε x 0 t - Dx M))
          GaussianSobolev.has_malliavin_derivative P W (fun M => T M * ρ t M) DG ∧
            ∀ M, |T M * ρ t M| + ‖DG M‖ ≤ G M := by
  obtain ⟨D, hD, hT, C, hC, hTb⟩ := common_cutoff_test_sobolev P hB W hW ε hEnv A χ hχ L y k test
  obtain ⟨Kx, hKx, Dx, hDx, hDxb, _⟩ := cutoff_free_energy_sobolev P hB W hW ε hEnv A χ hχ L x
  obtain ⟨C₀, c, hC₀, hc, hnorm⟩ := cutoff_normalized_exponential_bound (β := β) ε A χ hχ L
  let R := C₀ / β.val
  have hR : 0 < R := div_pos hC₀ β.property
  let Kt := |(x : ℝ)| + 2 * (2 * L.val + A) + 1
  have hL : 0 < L.val := (add_pos_of_nonneg_of_pos A.coe_nonneg zero_lt_one).trans L.property
  have hKt : 0 < Kt := by dsimp only [Kt]; positivity
  let b := β.val * (Kt + Kx)
  have hb : 0 ≤ b := mul_nonneg β.property.le (add_nonneg hKt.le hKx.le)
  let G := fun M : PolynomialModel β φ.toFun =>
    ((1 + b) * R * C) * ((1 + envelope M) ^ 4 * Real.exp (c * envelope M))
  have hmoment := polynomial_exponential_envelope_memLp_two P hB 4 c hc.le
  refine ⟨D, Dx, hD, hDx, G, hmoment.const_mul _, ?_⟩
  have hρ := cutoff_density_sobolev P hB W hW ε hEnv A χ hχ L x Dx hDx Kx hDxb
  filter_upwards [hρ, ae_restrict_mem measurableSet_Ioc] with t hρt ht
  have hkt : ‖energyTest φ ε x 0 t‖ ≤ Kt := by
    have hh := (loading_bounds_provider φ ε x).2.2.1 t ht.1.le
    have hr : 0 ≤ |(x : ℝ)| + 2 * (2 * L.val + A) := by positivity
    have hn := norm_nonneg (energyTest φ ε x 0 t)
    dsimp only [Kt]
    nlinarith only [hh, ht.2, hr, hn, sq_nonneg (|(x : ℝ)| + 2 * (2 * L.val + A))]
  have hρb (M : PolynomialModel β φ.toFun) :
      let ρ := smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t
      0 ≤ ρ ∧ ρ ≤ R * Real.exp (c * envelope M) ∧
        ‖(β.val * ρ) • (energyTest φ ε x 0 t - Dx M)‖ ≤ b * ρ := by
    let cut := scaledSmoothCutoff M ε A χ hχ L
    have hn : 0 ≤ smoothDensity cut x t := (smoothQ_probability_provider cut x).1 t
    refine ⟨hn, ?_, ?_⟩
    · rw [smoothDensity_eq_exponential]
      have hκ := ((scaled_cutoff_properties_provider A χ hχ).1 L).2.1 (x + t)
      apply (mul_le_mul (div_le_div_of_nonneg_right hκ.2 β.property.le) (hnorm M x t ht)
        (Real.exp_nonneg _) (div_nonneg zero_le_one β.property.le)).trans_eq
      dsimp only [R]
      ring
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg β.property.le hn)]
      have hh : ‖energyTest φ ε x 0 t - Dx M‖ ≤ Kt + Kx :=
        (norm_sub_le _ _).trans (add_le_add hkt (hDxb M))
      exact (mul_le_mul_of_nonneg_left hh (mul_nonneg β.property.le hn)).trans_eq (by dsimp only [b]; ring)
  exact localized_test_density_product_sobolev P W hW hT hρt C R b c 4 hR.le hb hmoment hTb hρb

/-- The spatial Gaussian direction evaluates to the continuous convolution
velocity; pinned ZH-E6 (18). -/
theorem spatialTest_velocity_ae {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun))
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    (ε : PositiveReal)
    (hξ : ∀ i r, ∀ᵐ M ∂P, W (PiLp.single 2 i (φ.slopeTest ε r)) M = noise M.val ε i r)
    (x t : ℝ) : W (spatialTest φ ε x t) =ᵐ[P] fun M => velocity M.val ε x t := by
  let u : OneLevelNoise := PiLp.single 2 0 (φ.slopeTest ε (x + t))
  let v : OneLevelNoise := PiLp.single 2 0 (φ.slopeTest ε x)
  let w : OneLevelNoise := PiLp.single 2 1 (φ.slopeTest ε (x + t))
  have hk : spatialTest φ ε x t = (u - v) + w := by
    change PiLp.single 2 0 (_ - _) + _ = _
    rw [PiLp.single_sub]
  have hsum := hW.2.2.2.1 1 1 (u - v) w
  have hsub := hW.2.2.2.1 1 (-1) u v
  simp only [one_smul, neg_one_smul, one_mul, neg_one_mul, ← sub_eq_add_neg] at hsum hsub
  filter_upwards [hsum, hsub, hξ 0 (x + t), hξ 0 x, hξ 1 (x + t)] with M h₁ h₂ h₃ h₄ h₅
  rw [hk, h₁, h₂]
  change W u M - W v M + W w M = _
  rw [h₃, h₄, h₅]
  rfl

/-- The centered Hilbert contraction vanishes for the endpoint law;
pinned ZH-E6 (23), reusing its proved spatial-profile cancellation. -/
theorem centered_energy_spatial_cancellation {φ : RealMollifier} (ε : PositiveReal)
    (q : Measure ℝ) [IsProbabilityMeasure q] (x : ℝ)
    (hk : Integrable (energyTest φ ε x 0) q) :
    Integrable (fun t => inner ℝ (energyTest φ ε x 0 t - ∫ s, energyTest φ ε x 0 s ∂q)
      (spatialTest φ ε x t)) q ∧
    (∫ t, inner ℝ (energyTest φ ε x 0 t - ∫ s, energyTest φ ε x 0 s ∂q)
      (spatialTest φ ε x t) ∂q) = 0 := by
  have hi (i : Fin 2) := (centered_cancellation_provider φ ε q x i).2.2.1
  have hz (i : Fin 2) := (centered_cancellation_provider φ ε q x i).2.2.2
  simp_rw [centered_energy_spatial_inner ε q x _ hk]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ => hz i

/-- Gaussian duality for the actual common-cutoff test-density product,
using the continuous convolution version of the velocity;
pinned ZH-E6 (18)–(19). -/
theorem common_cutoff_gaussian_ibp {β : PositiveReal} {φ : RealMollifier}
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
    let ρ := fun t (M : PolynomialModel β φ.toFun) => smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t
    ∃ D : Fin m → PolynomialModel β φ.toFun → OneLevelNoise,
      ∃ Dx : PolynomialModel β φ.toFun → OneLevelNoise,
      (∀ j, GaussianSobolev.has_malliavin_derivative P W (f j) (D j)) ∧
      GaussianSobolev.has_malliavin_derivative P W
        (fun M => smoothF (scaledSmoothCutoff M ε A χ hχ L) x) Dx ∧
      ∃ G : PolynomialModel β φ.toFun → ℝ, MemLp G 2 P ∧
        ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2 * L.val + A)),
          let DG := fun M => ρ t M • (∑ j, testPartial test j (fun i => f i M) • D j M) +
            T M • ((β.val * ρ t M) • (energyTest φ ε x 0 t - Dx M))
          Integrable (fun M => T M * ρ t M * velocity M.val ε x t) P ∧
          Integrable (fun M => inner ℝ (DG M) (spatialTest φ ε x t)) P ∧
          (∫ M, T M * ρ t M * velocity M.val ε x t ∂P) =
            (∫ M, inner ℝ (DG M) (spatialTest φ ε x t) ∂P) ∧
          ∀ M, |T M * ρ t M| + ‖DG M‖ ≤ G M := by
  obtain ⟨D, Dx, hD, hDx, G, hG, hprod⟩ :=
    common_cutoff_product_sobolev P hB W hW ε hEnv A χ hχ L y k test x
  refine ⟨D, Dx, hD, hDx, G, hG, ?_⟩
  filter_upwards [hprod] with t ht
  obtain ⟨hi, hd, he⟩ := GaussianSobolev.gaussian_ibp_provider P W hW _ _ ht.1 (spatialTest φ ε x t)
  have heq := spatialTest_velocity_ae P W hW ε hξ x t
  have hmul := (EventuallyEq.rfl.mul heq : (fun M => _ * W (spatialTest φ ε x t) M) =ᵐ[P]
    (fun M => test.val (fun j => cutoffLevelFreeEnergy M ε A χ hχ L (y j) (k j)) *
      smoothDensity (scaledSmoothCutoff M ε A χ hχ L) x t * velocity M.val ε x t))
  exact ⟨hi.congr hmul, hd, (integral_congr_ae hmul).symm.trans he, ht.2⟩

end KPZHorizon.Zhang
