module

public import PathLaws.Polymer.StationaryOneLevel.LocalizationSmoothAux

@[expose] public section

/-!
Compact-maximum bounds and expected cutoff removal for pinned ZH-E6,
(13)–(14), (27)–(34). Importing this module exports all seventeen providers.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- Compact-maximum bounds used for the finite-cutoff Sobolev domain;
pinned ZH-E6 §7.5, (13)–(14). -/
theorem smooth_compact_bounds_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A L R : ℝ≥0) (hL : (A : ℝ) + 1 < L)
    (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A),
    tsupport χ.val ⊆ Icc (-(2 * (L : ℝ))) (2 * L) → ∀ a : Icc (-(A : ℝ)) A,
      let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
      smoothZ χ a (zeroTilt β) + (smoothZ χ a (zeroTilt β))⁻¹ ≤ C * Real.exp (C * S) ∧
      |smoothF χ a| ≤ C * (1 + S) ∧ ∀ t : ℝ, smoothDensity χ a t ≤ C * Real.exp (C * S) := by
  obtain ⟨D, hD, hb⟩ := compact_hamiltonian_velocity_bound (β := β) hφ ε A L R hL hR
  let B := 3 * β.val * D
  let F := 1 + β.val⁻¹ * (β.val + |Real.log β.val| + B)
  let C := β.val⁻¹ + Real.exp β.val + β.val⁻¹ * Real.exp β.val + F + 2 * B + 1
  have hβ : 0 < β.val := β.property
  have hβi : 0 < β.val⁻¹ := inv_pos.mpr hβ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hprod : 0 ≤ β.val⁻¹ * Real.exp β.val := by positivity
  have hc0 : β.val⁻¹ + Real.exp β.val ≤ C := by dsimp only [C]; linarith only [hprod, hF, hB]
  have hc2 : 2 * B ≤ C := by dsimp only [C]; linarith only [hβi, Real.exp_pos β.val, hprod, hF]
  have hcB : B ≤ C := by linarith only [hc2, hB]
  have hcF : F ≤ C := by dsimp only [C]; linarith only [hβi, Real.exp_pos β.val, hprod, hB]
  have hcd : β.val⁻¹ * Real.exp β.val ≤ C := by dsimp only [C]; linarith only [hβi, Real.exp_pos β.val, hF, hB]
  refine ⟨C, hC, fun M χ hs a => ?_⟩
  let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
  have hS : 0 ≤ S := le_max_of_le_left (norm_nonneg _)
  have hz : 0 < smoothZ χ a (zeroTilt β) := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hh (t : ℝ) (ht : |(a : ℝ) + t| ≤ 2 * L ∨ t ∈ Ioo (0 : ℝ) 1) :
      |hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t| ≤ 3 * D * S := by
    have h := (hb M.val a).2 t ht
    linarith only [h, abs_nonneg (velocity M.val ε a t)]
  -- The plateau controls Z from below; the supported exponential weight controls it from above.
  have hlo : Real.exp (-β.val - B * S) ≤ smoothZ χ a (zeroTilt β) := by
    have h := smoothZ_lower_of_hamiltonian_bound χ a (zeroTilt β) (3 * D * S)
      (fun t ht => hh t (Or.inr ht))
    convert h using 1
    congr 1
    dsimp only [B]
    ring
  have hup : smoothZ χ a (zeroTilt β) ≤ β.val⁻¹ * Real.exp (B * S) := by
    have h := cutoff_insertion_integral_bound M.val ε a χ.val 1 (3 * D * S)
      (fun u => by rw [abs_of_nonneg (χ.property.1.2.1 u).1]; exact (χ.property.1.2.1 u).2)
      (fun t _ ht => (le_abs_self _).trans (hh t (Or.inl
        (abs_le.mpr (hs (subset_tsupport χ.val ht))))))
      (((χ.property.2 a (zeroTilt β)).1).congr_fun
        (fun t _ => by simp only [smoothWeight, one_mul]) measurableSet_Ioi)
    have he (t : ℝ) : χ.val (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t =
        smoothWeight M.val ε χ.val a (zeroTilt β) t := by simp only [smoothWeight, one_mul]
    simp_rw [he] at h
    change |smoothZ χ a (zeroTilt β)| ≤ _ at h
    rw [abs_of_pos hz, one_mul] at h
    convert h using 1
    congr 2
    dsimp only [B]
    ring
  have hinv : (smoothZ χ a (zeroTilt β))⁻¹ ≤ Real.exp β.val * Real.exp (B * S) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (-β.val - B * S)) hlo
    rw [one_div, one_div, ← Real.exp_neg] at h
    apply h.trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ β.val⁻¹ * Real.exp (B * S) + Real.exp β.val * Real.exp (B * S) := add_le_add hup hinv
      _ = (β.val⁻¹ + Real.exp β.val) * Real.exp (B * S) := by ring
      _ ≤ _ := mul_le_mul hc0 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcB hS))
        (Real.exp_nonneg _) hC.le
  · have hlogl := (Real.le_log_iff_exp_le hz).mpr hlo
    have hlogu := Real.log_le_log hz hup
    rw [Real.log_mul (inv_ne_zero hβ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlogu
    have hlog : |Real.log (smoothZ χ a (zeroTilt β))| ≤ β.val + |Real.log β.val| + B * S := by
      apply abs_le.mpr
      constructor <;> linarith only [hlogl, hlogu, abs_nonneg (Real.log β.val), neg_abs_le (Real.log β.val), hβ]
    have hinner : β.val + |Real.log β.val| + B * S ≤ (β.val + |Real.log β.val| + B) * (1 + S) := by
      nlinarith only [hB, mul_nonneg (add_nonneg hβ.le (abs_nonneg (Real.log β.val))) hS]
    change |β.val⁻¹ * Real.log (smoothZ χ a (zeroTilt β))| ≤ _
    rw [abs_mul, abs_of_pos hβi]
    calc
      _ ≤ β.val⁻¹ * (β.val + |Real.log β.val| + B * S) := mul_le_mul_of_nonneg_left hlog hβi.le
      _ ≤ β.val⁻¹ * ((β.val + |Real.log β.val| + B) * (1 + S)) := mul_le_mul_of_nonneg_left hinner hβi.le
      _ ≤ F * (1 + S) := by dsimp only [F]; nlinarith only [hS]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcF (by positivity)
  · intro t
    have hnum : χ.val (a + t) * Real.exp
        (β.val * hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t) ≤ Real.exp (B * S) := by
      by_cases ht : χ.val (a + t) = 0
      · rw [ht, zero_mul]; exact Real.exp_nonneg _
      · apply (mul_le_of_le_one_left (Real.exp_nonneg _) (χ.property.1.2.1 _).2).trans
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (hh t (Or.inl (abs_le.mpr (hs (subset_tsupport χ.val ht)))))) hβ.le
        dsimp only [B]
        nlinarith only [hm]
    calc
      smoothDensity χ a t = β.val⁻¹ * (χ.val (a + t) * Real.exp
          (β.val * hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t)) *
          (smoothZ χ a (zeroTilt β))⁻¹ := by unfold smoothDensity; ring
      _ ≤ β.val⁻¹ * Real.exp (B * S) * (Real.exp β.val * Real.exp (B * S)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum hβi.le) hinv (inv_nonneg.mpr hz.le)
          (mul_nonneg hβi.le (Real.exp_nonneg _))
      _ = (β.val⁻¹ * Real.exp β.val) * Real.exp ((2 * B) * S) := by
        rw [show (2 * B) * S = B * S + B * S by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul hcd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc2 hS))
        (Real.exp_nonneg _) hC.le

/-- The finite-cutoff expected derivative is justified by compact-maximum
moments before the endpoint remainder identity is used; pinned ZH-E6 (27)–(28), §7.10. -/
theorem smooth_spatial_compact_bound_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A L R : ℝ≥0) (hL : (A : ℝ) + 1 < L)
    (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (χ : SmoothCutoff M.val ε A),
      tsupport χ.val ⊆ Icc (-(2 * (L : ℝ))) (2 * L) →
      (∀ u, |deriv χ.val u| ≤ D) → ∀ a : Icc (-(A : ℝ)) A,
      Integrable (velocity M.val ε a) (smoothQ χ a) ∧
      let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
      |(∫ t, velocity M.val ε a t ∂smoothQ χ a) + smoothRemainder χ a| ≤
        C * (1 + S) * Real.exp (C * S) := by
  obtain ⟨K, hK, hb⟩ := compact_hamiltonian_velocity_bound (β := β) hφ ε A L R hL hR
  obtain ⟨C₀, hC₀, hc⟩ := smooth_compact_bounds_provider (β := β) hφ ε A L R hL hR
  let B := 3 * β.val * K
  let N := |D| * β.val⁻¹ ^ 2 * C₀
  let C := 3 * K + N + C₀ + B + 1
  have hβ : 0 < β.val := β.property
  have hβi : 0 < β.val⁻¹ := inv_pos.mpr hβ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCK : 3 * K ≤ C := by dsimp only [C]; linarith only [hN, hC₀, hB]
  have hCN : N ≤ C := by dsimp only [C]; linarith only [hK, hC₀, hB]
  have hCB : C₀ + B ≤ C := by dsimp only [C]; linarith only [hK, hN]
  refine ⟨C, hC, fun M χ hs hd a => ?_⟩
  let S := compactMaximum M.val (2 * L + A + R * ⟨ε.val, ε.property.le⟩ + 2)
  have hS : 0 ≤ S := le_max_of_le_left (norm_nonneg _)
  have hz : 0 < smoothZ χ a (zeroTilt β) := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hi := (smoothQ_probability_provider χ a).2.2.2.2.2
  have hw (t : ℝ) : 0 ≤ smoothWeight M.val ε χ.val a (zeroTilt β) t :=
    mul_nonneg (χ.property.1.2.1 _).1 (Real.exp_nonneg _)
  -- On the supported endpoint law the velocity is bounded by the compact maximum.
  have hm := integral_mono ((integrable_smoothQ_iff χ a _).mp hi.abs)
    (((χ.property.2 a (zeroTilt β)).1).const_mul (3 * K * S)) (fun t => ?_)
  · rw [integral_const_mul] at hm
    have hmean : (∫ t, |velocity M.val ε a t| ∂smoothQ χ a) ≤ 3 * K * S := by
      rw [(integral_smoothQ χ a _ hi.abs).2]
      exact (div_le_iff₀ hz).mpr hm
    have hinv : (smoothZ χ a (zeroTilt β))⁻¹ ≤ C₀ * Real.exp (C₀ * S) := by
      have h := (hc M χ hs a).1
      linarith only [h, hz]
    have hnum : |∫ t in Ioi 0, deriv χ.val (a + t) *
        smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t| ≤
        |D| * β.val⁻¹ * Real.exp (B * S) := by
      have h := cutoff_insertion_integral_bound M.val ε a (deriv χ.val) |D| (3 * K * S)
        (fun u => (hd u).trans (le_abs_self D)) (fun t _ ht => ?_)
        ((χ.property.2 a (zeroTilt β)).2.2.2.1)
      · convert h using 1
        congr 2
        dsimp only [B]
        ring
      · have hx := abs_le.mpr (hs (support_deriv_subset ht))
        have hb' := (hb M.val a).2 t (Or.inl hx)
        nlinarith only [hb', le_abs_self (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t),
          abs_nonneg (velocity M.val ε a t)]
    have hr : |smoothRemainder χ a| ≤ N * Real.exp ((C₀ + B) * S) := by
      change |(β.val * smoothZ χ a (zeroTilt β))⁻¹ * _| ≤ _
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hβ hz)), mul_inv_rev]
      calc
        _ ≤ (C₀ * Real.exp (C₀ * S) * β.val⁻¹) * (|D| * β.val⁻¹ * Real.exp (B * S)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv hβi.le) hnum (abs_nonneg _)
            (by positivity)
        _ = _ := by
          rw [add_mul, Real.exp_add]
          dsimp only [N]
          ring
    refine ⟨hi, (abs_add_le _ _).trans ?_⟩
    have hev : 1 ≤ Real.exp (C * S) := Real.one_le_exp_iff.mpr (mul_nonneg hC.le hS)
    have hr' := hr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCB hS)) hN)
    have hv' : |∫ t, velocity M.val ε a t ∂smoothQ χ a| ≤ 3 * K * S :=
      abs_integral_le_integral_abs.trans hmean
    calc
      _ ≤ 3 * K * S + N * Real.exp (C * S) := add_le_add hv' hr'
      _ ≤ (3 * K * S + N) * Real.exp (C * S) := by
        have hcoef : 0 ≤ 3 * K * S := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hev hcoef]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hCN, mul_le_mul_of_nonneg_right hCK hS])
        (Real.exp_nonneg _)
  · by_cases ht : χ.val (a + t) = 0
    · simp only [smoothWeight, ht, zero_mul, mul_zero, le_refl]
    · have hv := (hb M.val a).2 t (Or.inl (abs_le.mpr (hs (subset_tsupport χ.val ht))))
      have hv' : |velocity M.val ε a t| ≤ 3 * K * S := by
        nlinarith only [hv, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t)]
      exact (mul_le_mul_of_nonneg_left hv' (hw t)).trans_eq (by ring)

/-- The convolution environment is jointly measurable in the input paths and
the spatial evaluation; pinned ZH-E6 §7.3, §7.6. -/
theorem measurable_environment_joint {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (i : Fin 2) : Measurable (fun z : PolynomialModel β φ × ℝ =>
      environment z.1.val ⟨ε.val, ε.property.le⟩ i z.2) := by
  have hp : Measurable (fun M : PolynomialModel β φ => fun j => originalPath M.val j) :=
    Measurable.of_eval fun j => (measurable_originalPath j).comp measurable_subtype_coe
  have hm := ((continuous_apply i).comp (continuous_mollification_provider φ hφ ε).2.1).measurable.comp
    ((hp.comp measurable_fst).prodMk measurable_snd)
  simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment]
  exact hm

/-- The deterministic cutoff weight is jointly measurable before integrating
over endpoints; pinned ZH-E6 §7.6, §7.10. -/
theorem measurable_smoothWeight_fixed {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (κ : ℝ → ℝ) (hκ : Measurable κ) (a : ℝ) (ℓ : Tilt β) :
    Measurable (fun z : PolynomialModel β φ × ℝ => smoothWeight z.1.val ε κ a ℓ z.2) := by
  have he (i : Fin 2) := measurable_environment_joint (β := β) hφ ε i
  have hh : Measurable (fun z : PolynomialModel β φ × ℝ =>
      hamiltonian (environment z.1.val ⟨ε.val, ε.property.le⟩) a 0 z.2) :=
    ((he 1).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).add
      (((he 0).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
        ((he 0).comp (measurable_fst.prodMk measurable_const)))
  exact (hκ.comp (measurable_const.add measurable_snd)).mul
    (((measurable_const.mul measurable_snd).add
      (measurable_const.mul (hh.sub measurable_snd))).exp)

/-- Remainders with a fixed deterministic cutoff are measurable in the
environment; pinned ZH-E6 §7.10, (34). -/
theorem measurable_cutoff_remainder {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (κ : ℝ → ℝ) (hκ : Measurable κ)
    (cut : (M : PolynomialModel β φ) → SmoothCutoff M.val ε A)
    (hcut : ∀ M, (cut M).val = κ) (a : Icc (-(A : ℝ)) A) :
    Measurable (fun M => smoothRemainder (cut M) a) := by
  have hz : Measurable (fun M : PolynomialModel β φ =>
      ∫ t in Ioi 0, smoothWeight M.val ε κ a (zeroTilt β) t) :=
    (measurable_smoothWeight_fixed hφ ε κ hκ a (zeroTilt β)).stronglyMeasurable.integral_prod_right'.measurable
  have hn : Measurable (fun M : PolynomialModel β φ => ∫ t in Ioi 0,
      deriv κ (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t) :=
    (((measurable_deriv κ).comp (measurable_const.add measurable_snd)).mul
      (measurable_smoothWeight_fixed hφ ε _ measurable_const a (zeroTilt β))).stronglyMeasurable.integral_prod_right'.measurable
  have h : Measurable (fun M : PolynomialModel β φ =>
      (β.val * ∫ t in Ioi 0, smoothWeight M.val ε κ a (zeroTilt β) t)⁻¹ *
        ∫ t in Ioi 0, deriv κ (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t) :=
    (measurable_const.mul hz).inv.mul hn
  simpa only [smoothRemainder, smoothZ, hcut] using h

/-- The `C/L` cutoff derivative bound is used only for pathwise remainder
convergence; pinned ZH-E6 §7.9–10, (33). -/
theorem smooth_remainder_tendsto_zero {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (M : PolynomialModel β φ)
    (a : Icc (-(A : ℝ)) A) :
    Tendsto (fun L => smoothRemainder (cut M L) a) (Filter.comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨D, hd⟩ := (scaled_cutoff_properties_provider A χ hχ).2.2.2
  let Z₀ := Z M.val ⟨ε.val, ε.property.le⟩ a 0
  have hz0 : 0 < Z₀ := (partition_pos_provider M.val ⟨ε.val, ε.property.le⟩ a 0 fullCutoff (zeroTilt β)).2
  have hLp (L : CutoffScale A) : 0 < L.val := by linarith only [L.property, A.coe_nonneg]
  have hi : IntegrableOn (smoothWeight M.val ε (fun _ => 1) a (zeroTilt β)) (Ioi 0) :=
    ((uncutSmoothCutoff hφ M ε A).property.2 a (zeroTilt β)).1
  have hfull : (∫ t in Ioi 0, smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t) = Z₀ :=
    smoothZ_uncut hφ M ε A a
  have hbound (L : CutoffScale A) : |smoothRemainder (cut M L) a| ≤
      (β.val * smoothZ (cut M L) a (zeroTilt β))⁻¹ * ((|D| + 1) / L.val * Z₀) := by
    have hnum := norm_integral_le_of_norm_le
      (f := fun t => deriv (cut M L).val (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t)
      (hi.const_mul ((|D| + 1) / L.val))
      (Eventually.of_forall fun t => ?_)
    · simp only [Real.norm_eq_abs, integral_const_mul, hfull] at hnum
      change |(β.val * smoothZ (cut M L) a (zeroTilt β))⁻¹ * _| ≤ _
      have hz : 0 < smoothZ (cut M L) a (zeroTilt β) := ((cut M L).property.2 a (zeroTilt β)).2.2.2.2
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos β.property hz))]
      exact mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (mul_pos β.property hz).le)
    · change ‖deriv (cut M L).val (a + t) * smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t‖ ≤ _
      have he : 0 ≤ smoothWeight M.val ε (fun _ => 1) a (zeroTilt β) t :=
        mul_nonneg zero_le_one (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he, hcut]
      exact mul_le_mul_of_nonneg_right ((hd L (a + t)).trans
        (div_le_div_of_nonneg_right (by linarith only [le_abs_self D]) (hLp L).le)) he
  have hz := (smooth_cutoff_convergence_provider hφ ε A χ hχ cut hcut M a).2.1
  have hzlim := (hz.const_mul β.val).inv₀ (mul_ne_zero β.property.ne' hz0.ne')
  have hscale : Tendsto (fun L : CutoffScale A => (|D| + 1) / L.val)
      (Filter.comap Subtype.val atTop) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_comap : Tendsto (Subtype.val : CutoffScale A → ℝ)
        (Filter.comap Subtype.val atTop) atTop)).const_mul (|D| + 1)
  have hlim := hzlim.mul (hscale.mul_const Z₀)
  simp only [zero_mul, mul_zero] at hlim
  exact squeeze_zero_norm (fun L => by simpa only [Real.norm_eq_abs] using hbound L) hlim

/-- The product of the logarithm and remainder majorants is bounded by an
envelope moment already proved integrable; pinned ZH-E6 (32). -/
theorem polynomial_remainder_majorant (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    (1 + x ^ 4) * (1 + x ^ 5 + Real.exp (c * x)) ≤
      6 * ((1 + x) ^ 9 * Real.exp (c * x)) := by
  have hx1 : 1 ≤ 1 + x := le_add_of_nonneg_right hx
  have hp4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ hx1
  have hp5 : 1 ≤ (1 + x) ^ 5 := one_le_pow₀ hx1
  have hx4 := pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one : x ≤ 1 + x) 4
  have hx5 := pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one : x ≤ 1 + x) 5
  have he : 1 ≤ Real.exp (c * x) := Real.one_le_exp_iff.mpr (mul_nonneg hc hx)
  have hp5e : (1 + x) ^ 5 ≤ (1 + x) ^ 5 * Real.exp (c * x) :=
    le_mul_of_one_le_right (pow_nonneg (by positivity) 5) he
  have hep5 : Real.exp (c * x) ≤ (1 + x) ^ 5 * Real.exp (c * x) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) hp5
  have hb4 : 1 + x ^ 4 ≤ 2 * (1 + x) ^ 4 := by linarith only [hp4, hx4]
  have hb5 : 1 + x ^ 5 + Real.exp (c * x) ≤ 3 * ((1 + x) ^ 5 * Real.exp (c * x)) := by
    linarith only [hp5, hx5, hp5e, hep5]
  apply (mul_le_mul hb4 hb5 (by positivity) (by positivity)).trans_eq
  ring

/-- The cutoff remainder converges pathwise and after multiplication by the
varying test factor dominated in (11); pinned ZH-E6 §7.9–10, (33)–(34). -/
theorem smooth_expected_remainder_vanishes_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (P : Measure (PolynomialModel β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (ε : PositiveReal) (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ)
    (cut : (M : PolynomialModel β φ) → CutoffScale A → SmoothCutoff M.val ε A)
    (hcut : ∀ M L, (cut M L).val = scaledCutoff χ L) (a : Icc (-(A : ℝ)) A)
    (T : CutoffScale A → PolynomialModel β φ → ℝ) (hTm : ∀ L, AEMeasurable (T L) P)
    (hTb : ∃ C : ℝ, ∀ L, ∀ᵐ M ∂P, |T L M| ≤ C * (1 + envelope M ^ 4)) :
    (∀ M, Tendsto (fun L => smoothRemainder (cut M L) a) (Filter.comap Subtype.val atTop) (𝓝 0)) ∧
    (∀ L, Integrable (fun M => T L M * smoothRemainder (cut M L) a) P) ∧
    Tendsto (fun L => ∫ M, T L M * smoothRemainder (cut M L) a ∂P)
      (Filter.comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hr⟩ := smooth_remainder_bound_provider (β := β) hφ ε A
  obtain ⟨K, hTK⟩ := hTb
  let H (L : CutoffScale A) (M : PolynomialModel β φ) :=
    |K| * (1 + envelope M ^ 4) * |smoothRemainder (cut M L) a|
  let G (M : PolynomialModel β φ) :=
    6 * |K| * C * ((1 + envelope M) ^ 9 * Real.exp (c * envelope M))
  have hpath := fun M => smooth_remainder_tendsto_zero hφ ε A χ hχ cut hcut M a
  have hEm : Measurable (fun M : PolynomialModel β φ => envelope M) :=
    (measurable_polynomialEnvelope.comp measurable_subtype_coe).ennreal_toReal
  have hRm (L : CutoffScale A) : Measurable (fun M => smoothRemainder (cut M L) a) :=
    measurable_cutoff_remainder hφ ε A (scaledCutoff χ L)
      ((scaled_cutoff_properties_provider A χ hχ).1 L).1.continuous.measurable
      (fun M => cut M L) (fun M => hcut M L) a
  have hHm (L : CutoffScale A) : Measurable (H L) :=
    (measurable_const.mul (measurable_const.add (hEm.pow_const 4))).mul
      ((continuous_abs.measurable).comp (hRm L))
  -- The source majorant PJ is a polynomial times a linear exponential, not exp(CM⁴).
  have hGi : Integrable G P := by
    have h := (envelope_moments_provider P hB 9 c (by norm_num) hc.le).const_mul (6 * |K| * C)
    change Integrable (fun M => 6 * |K| * C * ((1 + envelope M) ^ 9 * Real.exp (c * envelope M))) P
    convert h using 1
    funext M
    rw [← Real.rpow_natCast]
    norm_num
  have hdom (L : CutoffScale A) (M : PolynomialModel β φ) : ‖H L M‖ ≤ G M := by
    have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    change |(|K| * (1 + envelope M ^ 4) * |smoothRemainder (cut M L) a|)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ |K| * (1 + envelope M ^ 4) * (C * (1 + envelope M ^ 5 + Real.exp (c * envelope M))) :=
        mul_le_mul_of_nonneg_left (hr M (cut M L) a).2 (by positivity)
      _ = (|K| * C) * ((1 + envelope M ^ 4) * (1 + envelope M ^ 5 + Real.exp (c * envelope M))) := by ring
      _ ≤ (|K| * C) * (6 * ((1 + envelope M) ^ 9 * Real.exp (c * envelope M))) :=
        mul_le_mul_of_nonneg_left (polynomial_remainder_majorant _ _ hE hc.le) (by positivity)
      _ = G M := by dsimp only [G]; ring
  have hHi (L : CutoffScale A) : Integrable (H L) P :=
    hGi.mono' (hHm L).aestronglyMeasurable (Eventually.of_forall fun M => hdom L M)
  have hTR (L : CutoffScale A) : ∀ᵐ M ∂P,
      ‖T L M * smoothRemainder (cut M L) a‖ ≤ H L M := by
    filter_upwards [hTK L] with M hM
    rw [Real.norm_eq_abs, abs_mul]
    have hK : |T L M| ≤ |K| * (1 + envelope M ^ 4) :=
      hM.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
  have hTi (L : CutoffScale A) : Integrable (fun M => T L M * smoothRemainder (cut M L) a) P :=
    (hHi L).mono' ((hTm L).mul (hRm L).aemeasurable).aestronglyMeasurable (hTR L)
  -- Apply dominated convergence to H_L, so per-cutoff null sets in the test bound need not be intersected.
  have hHlim (M : PolynomialModel β φ) : Tendsto (fun L => H L M)
      (Filter.comap Subtype.val atTop) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      ((hpath M).abs.const_mul (|K| * (1 + envelope M ^ 4)))
  have hInt := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun L => (hHm L).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun M => hdom L M) hGi
    (Eventually.of_forall fun M => hHlim M)
  refine ⟨hpath, hTi, ?_⟩
  exact squeeze_zero_norm (fun L => norm_integral_le_of_norm_le (hHi L) (hTR L))
    (by simpa only [integral_zero] using hInt)

end PathLaws.StationaryOneLevel
