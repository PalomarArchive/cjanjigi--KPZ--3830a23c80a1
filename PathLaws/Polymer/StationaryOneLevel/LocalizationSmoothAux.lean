module

public import PathLaws.Polymer.StationaryOneLevel.Localization
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
Uniform smooth-cutoff estimates for pinned ZH-E6 §7.4, (6)–(9).
The short-interval lower bound and the pathwise tail bound precede Jensen.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- The finite Brownian envelope is at least one; pinned ZH-E6 (2). -/
theorem one_le_envelope {β : PositiveReal} {φ : ℝ → ℝ} (M : PolynomialModel β φ) :
    1 ≤ envelope M := by
  have h : (1 : ℝ≥0∞) ≤ polynomialEnvelope M.val := le_self_add
  exact_mod_cast ENNReal.toReal_mono M.property.ne h

/-- The Hamiltonian and spatial insertions share polynomial endpoint growth;
pinned ZH-E6 (4)–(5), (9), (30). -/
theorem hamiltonian_velocity_growth {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ D : ℝ, 0 < D ∧
    ∀ (M : PolynomialModel β φ) (a : Icc (-(A : ℝ)) A) (t : ℝ), 0 ≤ t →
      |hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t| +
        |velocity M.val ε a t| + |noise M.val ε 0 a| +
        |environment M.val ⟨ε.val, ε.property.le⟩ 1 a| ≤
          D * envelope M * (1 + t ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, hg⟩ := mollified_polynomial_growth_provider φ hφ ε
  let D := 5 * C * (1 + (A : ℝ) ^ (3 / 4 : ℝ))
  refine ⟨D, by dsimp only [D]; positivity, fun M a t ht => ?_⟩
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have ha : |(a : ℝ)| ≤ A := abs_le.mpr a.property
  have hpa := Real.rpow_le_rpow (abs_nonneg _) ha (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hpt : |(a : ℝ) + t| ^ (3 / 4 : ℝ) ≤ (A : ℝ) ^ (3 / 4 : ℝ) + t ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by
      rw [abs_of_nonneg ht]; exact add_le_add ha le_rfl)) (by norm_num)).trans
        (Real.rpow_add_le_add_rpow A.coe_nonneg ht (by norm_num) (by norm_num))
  have hpoly : 2 * (1 + |(a : ℝ) + t| ^ (3 / 4 : ℝ)) +
      3 * (1 + |(a : ℝ)| ^ (3 / 4 : ℝ)) ≤
      5 * (1 + (A : ℝ) ^ (3 / 4 : ℝ)) * (1 + t ^ (3 / 4 : ℝ)) := by
    nlinarith only [hpa, hpt, Real.rpow_nonneg ht (3 / 4 : ℝ),
      mul_nonneg (Real.rpow_nonneg A.coe_nonneg (3 / 4 : ℝ)) (Real.rpow_nonneg ht (3 / 4 : ℝ))]
  have h0 := hg β M 0 (a + t)
  have h1 := hg β M 1 (a + t)
  have h2 := hg β M 0 a
  have h3 := hg β M 1 a
  have hh := abs_add_le (environment M.val ⟨ε.val, ε.property.le⟩ 1 (a + t))
    (environment M.val ⟨ε.val, ε.property.le⟩ 0 (a + t) - environment M.val ⟨ε.val, ε.property.le⟩ 0 a)
  have hh' := abs_sub (environment M.val ⟨ε.val, ε.property.le⟩ 0 (a + t))
    (environment M.val ⟨ε.val, ε.property.le⟩ 0 a)
  have hv := abs_add_le (noise M.val ε 0 (a + t) - noise M.val ε 0 a) (noise M.val ε 1 (a + t))
  have hv' := abs_sub (noise M.val ε 0 (a + t)) (noise M.val ε 0 a)
  have hm := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC.le hE)
  dsimp only [D, hamiltonian, velocity]
  simp only [↓reduceIte]
  nlinarith only [h0, h1, h2, h3, hh, hh', hv, hv', hm,
    abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 0 a), abs_nonneg (noise M.val ε 1 a)]

/-- Restricting the partition integral to the unit plateau gives its lower
bound before taking a logarithm; pinned ZH-E6 (6), (13). -/
theorem smoothZ_lower_of_hamiltonian_bound {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A)
    (ℓ : Tilt β) (B : ℝ)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1,
      |hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t| ≤ B) :
    Real.exp (-β.val * (B + 1)) ≤ smoothZ χ a ℓ := by
  have hi := (χ.property.2 a ℓ).1
  have hn (t : ℝ) : 0 ≤ smoothWeight M ε χ.val a ℓ t :=
    mul_nonneg (χ.property.1.2.1 _).1 (Real.exp_nonneg _)
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, Real.exp (-β.val * (B + 1)) := by
      simp only [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, smoothWeight M ε χ.val a ℓ t := by
      apply integral_mono_ae (integrable_const _) (hi.mono_set Ioo_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change Real.exp _ ≤ χ.val (a + t) * Real.exp _
      rw [χ.property.1.2.2.2 a a.property t ht, one_mul]
      apply Real.exp_le_exp.mpr
      have hh := (neg_abs_le (hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t)).trans'
        (neg_le_neg (hB t ht))
      have hl := mul_nonneg ℓ.property.1 ht.1.le
      have hm := mul_le_mul_of_nonneg_left hh β.property.le
      nlinarith only [hm, hl, mul_nonneg β.property.le (sub_nonneg.mpr ht.2.le)]
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall Ioo_subset_Ioi_self)

/-- The short-interval bound is uniform in all admissible cutoffs and tilts;
pinned ZH-E6 (6). -/
theorem smoothZ_polynomial_lower {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ B : ℝ, 0 < B ∧
    ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β),
      Real.exp (-B * (1 + envelope M)) ≤ smoothZ χ a ℓ := by
  obtain ⟨D, hD, hg⟩ := hamiltonian_velocity_growth hφ ε A
  refine ⟨β.val * (2 * D + 1), mul_pos β.property (by linarith only [hD]), fun M χ a ℓ => ?_⟩
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hh (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      |hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t| ≤ 2 * D * envelope M := by
    have hp : t ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    have h := hg M a t ht.1.le
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hp 1) (mul_nonneg hD.le hE)
    nlinarith only [h, hm, abs_nonneg (velocity M.val ε a t), abs_nonneg (noise M.val ε 0 a),
      abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 1 a)]
  apply (Real.exp_le_exp.mpr ?_).trans (smoothZ_lower_of_hamiltonian_bound χ a ℓ _ hh)
  nlinarith only [mul_nonneg (mul_nonneg β.property.le hD.le) hE, mul_nonneg β.property.le hE,
    mul_nonneg β.property.le hD.le]

/-- Young's tail bound gives a polynomial upper bound for both logarithms;
pinned ZH-E6 (5a), (7). -/
theorem smoothZ_polynomial_upper {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ U : ℝ, 0 < U ∧
    ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A)
    (ℓ : Tilt β), ℓ.val ≤ β.val / 2 → smoothZ χ a ℓ ≤ Real.exp (U * (1 + envelope M ^ 4)) := by
  obtain ⟨C, hC, htail⟩ := weighted_spatial_tail_provider hφ ε (Icc (-(A : ℝ)) A) isCompact_Icc (halfTilt β)
  let b (t : ℝ) := (1 + t ^ (3 / 4 : ℝ)) * Real.exp (-(β.val / 4) * t)
  have hb : IntegrableOn b (Ioi 0) := by
    have hi (s : ℝ) (hs : -1 < s) := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (b := β.val / 4) hs zero_lt_one (div_pos β.property (by norm_num))
    convert (hi 0 (by norm_num)).add (hi (3 / 4) (by norm_num)) using 1
    funext t
    simp only [b, Pi.add_apply, Real.rpow_zero, Real.rpow_one, one_mul, add_mul]
  let I := ∫ t in Ioi 0, b t
  let D := |C * I| + C + 1
  have hD : 0 < D := by dsimp only [D]; linarith only [hC, abs_nonneg (C * I)]
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith only [hC, abs_nonneg (C * I)]
  have hDC : C ≤ D := by dsimp only [D]; linarith only [abs_nonneg (C * I)]
  refine ⟨4 * D, mul_pos (by norm_num) hD, fun M χ a ℓ hℓ => ?_⟩
  let E := envelope M
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hE4 : E ≤ E ^ 4 := le_self_pow₀ (one_le_envelope M) (by decide)
  have hZ : smoothZ χ a ℓ ≤ C * (1 + E) * Real.exp (C * E + C * E ^ 4) * I := by
    have h := integral_mono_ae (χ.property.2 a ℓ).1
      (hb.const_mul (C * (1 + E) * Real.exp (C * E + C * E ^ 4))) ?_
    · simpa only [smoothZ, integral_const_mul] using h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hw : smoothWeight M.val ε χ.val a ℓ t ≤
        Real.exp ((halfTilt β).val * t + β.val *
          (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t - t)) := by
      apply (mul_le_of_le_one_left (Real.exp_nonneg _) (χ.property.1.2.1 _).2).trans
      apply Real.exp_le_exp.mpr
      change ℓ.val * t + _ ≤ β.val / 2 * t + _
      exact add_le_add (mul_le_mul_of_nonneg_right hℓ ht.le) le_rfl
    have hr := htail M a a.property t ht.le
    have he : -(β.val - (halfTilt β).val) * t / 2 = -(β.val / 4) * t := by
      change -(β.val - β.val / 2) * t / 2 = _
      ring
    rw [he] at hr
    exact hw.trans ((le_mul_of_one_le_right (Real.exp_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _))).trans (by simpa only [b, mul_assoc] using hr))
  have hCI : C * I ≤ Real.exp D := (le_abs_self _).trans
    ((by dsimp only [D]; linarith only [hC] : |C * I| ≤ D).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)))
  have hEI : 1 + E ≤ Real.exp E := by simpa only [add_comm] using Real.add_one_le_exp E
  calc
    smoothZ χ a ℓ ≤ (C * I) * (1 + E) * Real.exp (C * E + C * E ^ 4) := by nlinarith only [hZ]
    _ ≤ Real.exp D * Real.exp E * Real.exp (C * E + C * E ^ 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hCI hEI (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (D + E + C * E + C * E ^ 4) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change D + E + C * E + C * E ^ 4 ≤ 4 * D * (1 + E ^ 4)
      have h1 := mul_le_mul_of_nonneg_right hDC hE
      have h2 := mul_le_mul_of_nonneg_right hDC (pow_nonneg hE 4)
      have h3 := mul_le_mul_of_nonneg_left hE4 hD.le
      nlinarith only [hD.le, h1, h2, h3, hE4, mul_nonneg (sub_nonneg.mpr hD1) hE,
        mul_nonneg hD.le (pow_nonneg hE 4)]

/-- Jensen bounds the endpoint by the difference of tilted log partitions;
pinned ZH-E6 (8), after integrability has been established. -/
theorem smoothEndpoint_jensen {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β) :
    ℓ.val * smoothEndpoint χ a ≤ Real.log (smoothZ χ a ℓ) - Real.log (smoothZ χ a (zeroTilt β)) := by
  have hp := smoothQ_probability_provider χ a
  have : IsProbabilityMeasure (smoothQ χ a) := hp.2.2.2.1
  have he (t : ℝ) : smoothWeight M ε χ.val a (zeroTilt β) t * Real.exp (ℓ.val * t) =
      smoothWeight M ε χ.val a ℓ t := by
    simp only [smoothWeight, zeroTilt, zero_mul, zero_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hexp : Integrable (fun t => Real.exp (ℓ.val * t)) (smoothQ χ a) := by
    rw [integrable_smoothQ_iff]
    simpa only [he] using (χ.property.2 a ℓ).1
  have hj : Real.exp (∫ t, ℓ.val * t ∂smoothQ χ a) ≤
      ∫ t, Real.exp (ℓ.val * t) ∂smoothQ χ a :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hp.2.2.2.2.1.const_mul ℓ.val) hexp
  have hmgf := (integral_smoothQ χ a (fun t => Real.exp (ℓ.val * t)) hexp).2
  simp_rw [he] at hmgf
  rw [integral_const_mul, hmgf] at hj
  have hZ0 := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hZℓ := (χ.property.2 a ℓ).2.2.2.2
  have h := (Real.le_log_iff_exp_le (div_pos hZℓ hZ0)).mpr hj
  rwa [Real.log_div hZℓ.ne' hZ0.ne'] at h

/-- The short-interval lower bound and polynomial logarithm/endpoint dominator,
uniform over every admissible smooth cutoff and the uncut law; pinned ZH-E6 §7.4, (6)–(8). -/
theorem smooth_log_endpoint_bounds_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ)
    (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A),
      Real.exp (-C * (1 + envelope M)) ≤ smoothZ χ a (zeroTilt β) ∧
      |Real.log (smoothZ χ a (zeroTilt β))| + |Real.log (smoothZ χ a (halfTilt β))| +
        |smoothF χ a| + smoothEndpoint χ a ≤ C * (1 + envelope M ^ 4) := by
  obtain ⟨B, hB, hlower⟩ := smoothZ_polynomial_lower (β := β) hφ ε A
  obtain ⟨U, hU, hupper⟩ := smoothZ_polynomial_upper (β := β) hφ ε A
  let K := B + U + 1
  let ell := β.val / 2
  let C := B + (2 + β.val⁻¹ + 2 / ell) * K + 1
  have hK : 0 < K := by dsimp only [K]; linarith only [hB, hU]
  have hell : 0 < ell := half_pos β.property
  have hβi : 0 < β.val⁻¹ := inv_pos.mpr β.property
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCB : B ≤ C := by
    have hc : 0 ≤ (2 + β.val⁻¹ + 2 / ell) * K := by positivity
    dsimp only [C]
    linarith only [hc]
  -- Take logarithms only after both positive integral bounds have been proved.
  have hlog (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A)
      (a : Icc (-(A : ℝ)) A) (ℓ : Tilt β) (hℓ : ℓ.val ≤ β.val / 2) :
      |Real.log (smoothZ χ a ℓ)| ≤ K * (1 + envelope M ^ 4) := by
    have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
    have hE4 : envelope M ≤ envelope M ^ 4 := le_self_pow₀ (one_le_envelope M) (by decide)
    have hzpos := (χ.property.2 a ℓ).2.2.2.2
    have hlo : -B * (1 + envelope M) ≤ Real.log (smoothZ χ a ℓ) :=
      (Real.le_log_iff_exp_le hzpos).mpr (hlower M χ a ℓ)
    have hup : Real.log (smoothZ χ a ℓ) ≤ U * (1 + envelope M ^ 4) :=
      (Real.log_le_iff_le_exp hzpos).mpr (hupper M χ a ℓ hℓ)
    have hBK : B ≤ K := by dsimp only [K]; linarith only [hU]
    have hUK : U ≤ K := by dsimp only [K]; linarith only [hB]
    apply abs_le.mpr
    constructor
    · have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hE4 1) hB.le
      have h2 := mul_le_mul_of_nonneg_right hBK (show 0 ≤ 1 + envelope M ^ 4 by positivity)
      linarith only [hlo, h1, h2]
    · exact hup.trans (mul_le_mul_of_nonneg_right hUK (by positivity))
  refine ⟨C, hC, fun M χ a => ?_⟩
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · apply (Real.exp_le_exp.mpr ?_).trans (hlower M χ a (zeroTilt β))
    nlinarith only [mul_le_mul_of_nonneg_right hCB (show 0 ≤ 1 + envelope M by positivity)]
  have h0 := hlog M χ a (zeroTilt β) (by change (0 : ℝ) ≤ β.val / 2; exact hell.le)
  have hh := hlog M χ a (halfTilt β) le_rfl
  have hf : |smoothF χ a| ≤ β.val⁻¹ * K * (1 + envelope M ^ 4) := by
    change |β.val⁻¹ * Real.log (smoothZ χ a (zeroTilt β))| ≤ _
    rw [abs_mul, abs_of_pos hβi]
    exact (mul_le_mul_of_nonneg_left h0 hβi.le).trans_eq (by ring)
  -- Jensen is applied to the already integrable endpoint and exponential tilt.
  have hj := smoothEndpoint_jensen χ a (halfTilt β)
  have he : smoothEndpoint χ a ≤ (2 / ell) * K * (1 + envelope M ^ 4) := by
    apply (mul_le_mul_iff_left₀ hell).mp
    change smoothEndpoint χ a * ell ≤ _
    have halg : ((2 / ell) * K * (1 + envelope M ^ 4)) * ell =
        2 * K * (1 + envelope M ^ 4) := by field_simp
    rw [halg]
    change ell * smoothEndpoint χ a ≤ _ at hj
    nlinarith only [hj, h0, hh, le_abs_self (Real.log (smoothZ χ a (halfTilt β))),
      neg_abs_le (Real.log (smoothZ χ a (zeroTilt β)))]
  have hcoef : (2 + β.val⁻¹ + 2 / ell) * K ≤ C := by
    dsimp only [C]
    linarith only [hB]
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 1 + envelope M ^ 4 by positivity)
  nlinarith only [h0, hh, hf, he, hm]

/-- Localized endpoint laws charge only positive endpoints; pinned ZH-E6 (8). -/
theorem ae_smoothQ_pos {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) :
    ∀ᵐ t ∂smoothQ χ a, 0 < t := by
  have hac : smoothQ χ a ≪ volume.restrict (Ioi (0 : ℝ)) := by
    change ((reference β 0).withDensity _) ≪ _
    apply (withDensity_absolutelyContinuous _ _).trans
    change ((volume.restrict (Ioi (0 : ℝ))).withDensity _) ≪ _
    exact withDensity_absolutelyContinuous _ _
  exact hac.ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The spatial insertion has the polynomial dominator `J`, uniformly in cutoff;
pinned ZH-E6 §7.4, (9). -/
theorem smooth_velocity_bound_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ)
    (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A),
      Integrable (velocity M.val ε a) (smoothQ χ a) ∧
      (∫ t, |velocity M.val ε a t| ∂smoothQ χ a) + |noise M.val ε 0 a| ≤
        C * (envelope M + envelope M ^ 5) := by
  obtain ⟨D, hD, hg⟩ := hamiltonian_velocity_growth (β := β) hφ ε A
  obtain ⟨K, hK, hlog⟩ := smooth_log_endpoint_bounds_provider (β := β) hφ ε A
  refine ⟨3 * D + 2 * D * K + 1, by positivity, fun M χ a => ?_⟩
  have hp := smoothQ_probability_provider χ a
  have : IsProbabilityMeasure (smoothQ χ a) := hp.2.2.2.1
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hend : smoothEndpoint χ a ≤ K * (1 + envelope M ^ 4) := by
    have h := (hlog M χ a).2
    nlinarith only [h, abs_nonneg (Real.log (smoothZ χ a (zeroTilt β))),
      abs_nonneg (Real.log (smoothZ χ a (halfTilt β))), abs_nonneg (smoothF χ a)]
  have hnoise : |noise M.val ε 0 a| ≤ D * envelope M := by
    have h := hg M a 0 le_rfl
    simp only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), add_zero, mul_one] at h
    nlinarith only [h, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 0),
      abs_nonneg (velocity M.val ε a 0), abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 1 a)]
  -- Sublinear endpoint growth is bounded by 1+t, whose mean was bounded using Jensen.
  have hv : ∀ᵐ t ∂smoothQ χ a, |velocity M.val ε a t| ≤ 2 * D * envelope M * (1 + t) := by
    filter_upwards [ae_smoothQ_pos χ a] with t ht
    have hr : t ^ (3 / 4 : ℝ) ≤ 1 + t := by
      by_cases ht1 : t ≤ 1
      · exact (Real.rpow_le_one ht.le ht1 (by norm_num)).trans (le_add_of_nonneg_right ht.le)
      · exact (Real.rpow_le_self_of_one_le (le_of_not_ge ht1) (by norm_num)).trans
          (le_add_of_nonneg_left zero_le_one)
    have h := hg M a t ht.le
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hr 1) (mul_nonneg hD.le hE)
    nlinarith only [h, hm, mul_nonneg (mul_nonneg hD.le hE) ht.le,
      abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t),
      abs_nonneg (noise M.val ε 0 a), abs_nonneg (environment M.val ⟨ε.val, ε.property.le⟩ 1 a)]
  have hmean := integral_mono_ae hp.2.2.2.2.2.abs
    (((integrable_const (1 : ℝ)).add hp.2.2.2.2.1).const_mul (2 * D * envelope M)) hv
  have hI : (∫ t, (1 : ℝ) + t ∂smoothQ χ a) = 1 + smoothEndpoint χ a := by
    rw [integral_add (integrable_const _) hp.2.2.2.2.1]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  simp only [integral_const_mul] at hmean
  change (∫ t, |velocity M.val ε a t| ∂smoothQ χ a) ≤
    2 * D * envelope M * (∫ t, (1 : ℝ) + t ∂smoothQ χ a) at hmean
  rw [hI] at hmean
  have hcoef : 0 ≤ 2 * D * envelope M := by positivity
  have hm := mul_le_mul_of_nonneg_left hend hcoef
  have hpow : envelope M * envelope M ^ 4 = envelope M ^ 5 := by ring
  refine ⟨hp.2.2.2.2.2, ?_⟩
  change (∫ t, |velocity M.val ε a t| ∂smoothQ χ a) ≤ 2 * D * envelope M * (1 + smoothEndpoint χ a) at hmean
  nlinarith only [hmean, hnoise, hm, hpow, hE, pow_nonneg hE 5,
    mul_nonneg hD.le (pow_nonneg hE 5)]

/-- On the finite cutoff support, the compact path maximum controls the fields,
Hamiltonian and velocity; pinned ZH-E6 (13)–(14), after (27). -/
theorem compact_hamiltonian_velocity_bound {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A L R : ℝ≥0) (hL : (A : ℝ) + 1 < L)
    (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) : ∃ D : ℝ, 0 < D ∧
    ∀ (M : Model β φ) (a : Icc (-(A : ℝ)) A),
      let S := compactMaximum M (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
      (∀ i u, |u| ≤ 2 * (L : ℝ) + A + 2 →
        |environment M ⟨ε.val, ε.property.le⟩ i u| + |noise M ε i u| ≤ D * S) ∧
      ∀ t, (|a.val + t| ≤ 2 * L ∨ t ∈ Ioo (0 : ℝ) 1) →
        |hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t| + |velocity M ε a t| ≤ 3 * D * S := by
  obtain ⟨D, hD, hb⟩ := compact_mollification_bound_provider φ hφ ε R hR
  refine ⟨D, hD, fun M a => ?_⟩
  let S := compactMaximum M (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
  have hLp : 0 < (L : ℝ) := by linarith only [hL, A.coe_nonneg]
  have he (i : Fin 2) (u : ℝ) (hu : |u| ≤ 2 * (L : ℝ) + A + 2) :
      |environment M ⟨ε.val, ε.property.le⟩ i u| + |noise M ε i u| ≤ D * S := by
    have h := hb β M (2 * L + A + 2) i u (by exact_mod_cast hu)
    have hr : (2 * L + A + 2) + R * ⟨ε.val, ε.property.le⟩ =
        2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2 := by ring
    rw [hr] at h
    exact h
  refine ⟨he, fun t ht => ?_⟩
  have ha : |(a : ℝ)| ≤ A := abs_le.mpr a.property
  have hat : |(a : ℝ) + t| ≤ 2 * (L : ℝ) + A + 2 := by
    rcases ht with ht | ht
    · linarith only [ht, A.coe_nonneg]
    · have h := (abs_add_le (a : ℝ) t).trans (add_le_add ha (abs_of_pos ht.1).le)
      linarith only [h, ht.2, hLp]
  have h0 := he 0 (a + t) hat
  have h1 := he 1 (a + t) hat
  have h2 := he 0 a (by linarith only [ha, hLp])
  have hh := abs_add_le (environment M ⟨ε.val, ε.property.le⟩ 1 (a + t))
    (environment M ⟨ε.val, ε.property.le⟩ 0 (a + t) - environment M ⟨ε.val, ε.property.le⟩ 0 a)
  have hh' := abs_sub (environment M ⟨ε.val, ε.property.le⟩ 0 (a + t)) (environment M ⟨ε.val, ε.property.le⟩ 0 a)
  have hv := abs_add_le (noise M ε 0 (a + t) - noise M ε 0 a) (noise M ε 1 (a + t))
  have hv' := abs_sub (noise M ε 0 (a + t)) (noise M ε 0 a)
  dsimp only [hamiltonian, velocity]
  simp only [↓reduceIte]
  nlinarith only [h0, h1, h2, hh, hh', hv, hv']

/-- An integrable bounded supported insertion is controlled by the exponential reference
tail and a compact Hamiltonian bound; pinned ZH-E6 (13), (26)–(27). -/
theorem cutoff_insertion_integral_bound {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ)
    (ε : PositiveReal) (a : ℝ) (k : ℝ → ℝ) (D B : ℝ) (hk : ∀ r, |k r| ≤ D)
    (hH : ∀ t ∈ Ioi (0 : ℝ), k (a + t) ≠ 0 →
      hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t ≤ B)
    (hki : IntegrableOn (fun t => k (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t) (Ioi 0)) :
    |∫ t in Ioi 0, k (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t| ≤
      D * β.val⁻¹ * Real.exp (β.val * B) := by
  have hD : 0 ≤ D := (abs_nonneg (k 0)).trans (hk 0)
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr β.property) 0).const_mul (D * Real.exp (β.val * B))
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖k (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t‖ ≤
        D * Real.exp (β.val * B) * Real.exp (-β.val * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hz : k (a + t) = 0
    · simp only [hz, zero_mul, norm_zero]
      positivity
    · simp only [smoothWeight, zeroTilt, zero_mul, zero_add, one_mul, Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm := mul_le_mul (hk (a + t)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hH t ht hz) t) β.property.le))
          (Real.exp_nonneg _) hD
      apply hm.trans_eq
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have h := (norm_integral_le_integral_norm _).trans (integral_mono_ae hki.norm hi hbound)
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr β.property), mul_zero,
    Real.exp_zero, neg_div_neg_eq, one_div, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- The inverse and remainder bounds are uniform in cutoff; the product with
`P=C(1+M⁴)` is integrable by `envelope_moments`; pinned ZH-E6 §7.9, (30)–(32). -/
theorem smooth_remainder_bound_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A) (a : Icc (-(A : ℝ)) A),
      smoothG χ a ≤ Real.exp (C * (1 + envelope M)) ∧
      |smoothRemainder χ a| ≤ C * (1 + envelope M ^ 5 + Real.exp (c * envelope M)) := by
  obtain ⟨B, hB, hl⟩ := smoothZ_polynomial_lower (β := β) hφ ε A
  obtain ⟨D, hD, hg⟩ := hamiltonian_velocity_growth (β := β) hφ ε A
  obtain ⟨K, hK, hv⟩ := smooth_velocity_bound_provider (β := β) hφ ε A
  let c := B + β.val * D + 1
  let C := c + 1 + β.val⁻¹ * Real.exp c + 2 * K
  have hβ : 0 < β.val := β.property
  have hβi : 0 < β.val⁻¹ := inv_pos.mpr hβ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCc : c ≤ C := by
    have h : 0 ≤ β.val⁻¹ * Real.exp c := by positivity
    dsimp only [C]
    linarith only [h, hK]
  refine ⟨C, c, hC, hc, fun M χ a => ?_⟩
  have hp := smoothQ_probability_provider χ a
  have : IsProbabilityMeasure (smoothQ χ a) := hp.2.2.2.1
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hE5 : envelope M ≤ envelope M ^ 5 := le_self_pow₀ (one_le_envelope M) (by decide)
  have hZ : 0 < smoothZ χ a (zeroTilt β) := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hen : |environment M.val ⟨ε.val, ε.property.le⟩ 1 a| ≤ D * envelope M := by
    have h := hg M a 0 le_rfl
    simp only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), add_zero, mul_one] at h
    nlinarith only [h, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 0),
      abs_nonneg (velocity M.val ε a 0), abs_nonneg (noise M.val ε 0 a)]
  -- The unit plateau controls the inverse vertical ratio without a positive Z moment.
  have hG : smoothG χ a ≤ Real.exp (c * (1 + envelope M)) := by
    have h := div_le_div_of_nonneg_left (Real.exp_nonneg
      (β.val * environment M.val ⟨ε.val, ε.property.le⟩ 1 a))
      (Real.exp_pos (-B * (1 + envelope M))) (hl M χ a (zeroTilt β))
    rw [← Real.exp_sub] at h
    apply h.trans (Real.exp_le_exp.mpr ?_)
    have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hen) β.property.le
    dsimp only [c]
    nlinarith only [hm, hE, mul_nonneg β.property.le hD.le]
  have hsum : (∫ t, noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) ∂smoothQ χ a) =
      (∫ t, velocity M.val ε a t ∂smoothQ χ a) + noise M.val ε 0 a := by
    have he (t : ℝ) : noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) =
        velocity M.val ε a t + noise M.val ε 0 a := by unfold velocity; ring
    simp_rw [he]
    rw [integral_add hp.2.2.2.2.2 (integrable_const _)]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hsumabs : |∫ t, noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) ∂smoothQ χ a| ≤
      K * (envelope M + envelope M ^ 5) := by
    rw [hsum]
    calc
      _ ≤ |∫ t, velocity M.val ε a t ∂smoothQ χ a| + |noise M.val ε 0 a| := abs_add_le _ _
      _ ≤ (∫ t, |velocity M.val ε a t| ∂smoothQ χ a) + |noise M.val ε 0 a| :=
        add_le_add abs_integral_le_integral_abs le_rfl
      _ ≤ _ := (hv M χ a).2
  have hGn : 0 ≤ smoothG χ a := div_nonneg (Real.exp_nonneg _) hZ.le
  have hr := (smooth_endpoint_identity_provider hφ M ε A χ a).2
  have hR : |smoothRemainder χ a| ≤ 1 + β.val⁻¹ * Real.exp c * Real.exp (c * envelope M) +
      2 * K * envelope M ^ 5 := by
    rw [hr]
    simp only [div_eq_mul_inv]
    have htri := (abs_sub (1 - smoothG χ a / β.val)
      (∫ t, noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) ∂smoothQ χ a)).trans
        (add_le_add (abs_sub 1 (smoothG χ a / β.val)) le_rfl)
    rw [abs_one, abs_of_nonneg (div_nonneg hGn β.property.le)] at htri
    simp only [div_eq_mul_inv] at htri
    have hm := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr β.property.le)
    have hex : Real.exp (c * (1 + envelope M)) = Real.exp c * Real.exp (c * envelope M) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex] at hm
    nlinarith only [htri, hsumabs, hm, mul_le_mul_of_nonneg_left hE5 hK.le]
  refine ⟨hG.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hCc (show 0 ≤ 1 + envelope M by positivity))), ?_⟩
  have hCe : β.val⁻¹ * Real.exp c ≤ C := by dsimp only [C]; linarith only [hc, hK]
  have hCK : 2 * K ≤ C := by
    have h : 0 ≤ β.val⁻¹ * Real.exp c := by positivity
    dsimp only [C]
    linarith only [hc, h]
  have hC1 : 1 ≤ C := by
    have h : 0 ≤ β.val⁻¹ * Real.exp c := by positivity
    dsimp only [C]
    linarith only [hc, hK, h]
  nlinarith only [hR, hC1, mul_le_mul_of_nonneg_right hCe (Real.exp_nonneg (c * envelope M)),
    mul_le_mul_of_nonneg_right hCK (pow_nonneg hE 5)]

end PathLaws.StationaryOneLevel
