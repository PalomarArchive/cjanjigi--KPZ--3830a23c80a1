module

public import PathLaws.Polymer.StationaryOneLevel.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The deterministic domain of the one-level model

Pinned ZH-E6 §7.3, (4)–(5a), and §7.6: compactly supported convolution
preserves polynomial growth, which implies all the required path integrals
are finite and strictly positive.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- Translation preserves the three-quarter-power bound used in pinned
ZH-E6 §7.3, (5). -/
theorem translated_three_quarters_le (x t : ℝ) (ht : 0 ≤ t) :
    |x + t| ^ (3 / 4 : ℝ) ≤ |x| ^ (3 / 4 : ℝ) + t ^ (3 / 4 : ℝ) := by
  have hab : |x + t| ≤ |x| + t := by
    simpa only [abs_of_nonneg ht] using abs_add_le x t
  exact (Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num)).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) ht (by norm_num) (by norm_num))

/-- A polynomially bounded continuous environment has finite positive
one-jump integrals for every cutoff and tilt; pinned ZH-E6 §7.3, (5a). -/
theorem integral_domain_of_polynomial (β : PositiveReal) (B : Environment)
    (hB : ∀ i, Continuous (B i)) (m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ i t, |B i t| ≤ m * (1 + |t| ^ (3 / 4 : ℝ))) :
    integral_domain β B := by
  intro x k R ℓ
  have hR : (0 : ℝ≥0∞) < R.val := lt_of_lt_of_le zero_lt_one R.property
  fin_cases k
  · change Integrable (weight β B x 0 R ℓ) (reference β 0) ∧
      0 < normalization β 0 * ∫ t, weight β B x 0 R ℓ t ∂reference β 0
    let H := hamiltonian B x 0
    let A := 3 * m * (1 + |x| ^ (3 / 4 : ℝ))
    let δ := (β.val - ℓ.val) / 2
    let a := β.val * A
    let C := a + a ^ 4 / δ ^ 3
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have ha : 0 ≤ a := mul_nonneg β.property.le hA
    have hδ : 0 < δ := half_pos (sub_pos.mpr ℓ.property.2)
    have hc : Continuous H := by
      change Continuous (fun t => B 1 (x + t) + (B 0 (x + t) - B 0 x))
      exact ((hB 1).comp (continuous_const.add continuous_id)).add
        (((hB 0).comp (continuous_const.add continuous_id)).sub continuous_const)
    -- Sum the three path evaluations in the one-jump Hamiltonian.
    have hH (t : ℝ) (ht : 0 ≤ t) : H t ≤ A * (1 + t ^ (3 / 4 : ℝ)) := by
      have hp := translated_three_quarters_le x t ht
      have hp0 : 0 ≤ |x| ^ (3 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hp1 : 0 ≤ t ^ (3 / 4 : ℝ) := Real.rpow_nonneg ht _
      have hpoly : 2 * (1 + |x + t| ^ (3 / 4 : ℝ)) + (1 + |x| ^ (3 / 4 : ℝ)) ≤
          3 * (1 + |x| ^ (3 / 4 : ℝ)) * (1 + t ^ (3 / 4 : ℝ)) := by
        nlinarith only [hp, hp1, mul_nonneg hp0 hp1]
      have hm' := mul_le_mul_of_nonneg_left hpoly hm
      have h0 := hb 0 (x + t)
      have h1 := hb 1 (x + t)
      have h2 := hb 0 x
      have he0 := le_abs_self (B 0 (x + t))
      have he1 := le_abs_self (B 1 (x + t))
      have he2 := neg_le_abs (B 0 x)
      dsimp only [H, hamiltonian, A]
      simp only [↓reduceIte]
      nlinarith only [hm', h0, h1, h2, he0, he1, he2]
    -- Young's inequality absorbs the sublinear growth into half the decay.
    have hexp (t : ℝ) (ht : 0 ≤ t) :
        ℓ.val * t + β.val * (H t - t) ≤ C + (-δ) * t := by
      have hh := mul_le_mul_of_nonneg_left (hH t ht) β.property.le
      have hy := PathLaws.mul_rpow_three_quarters_le a δ t ha hδ ht
      dsimp only [C, a, δ] at hy hh ⊢
      nlinarith only [hh, hy]
    let g : ℝ → ℝ := fun t => β.val * Real.exp (ℓ.val * t + β.val * (H t - t))
    have hgc : Continuous g := by dsimp only [g]; fun_prop
    have hgi : IntegrableOn g (Ioi 0) := by
      apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).const_mul
        (β.val * Real.exp C)).mono' hgc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos β.property (Real.exp_pos _))]
      calc
        g t ≤ β.val * Real.exp (C + (-δ) * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp t ht.le)) β.property.le
        _ = β.val * Real.exp C * Real.exp ((-δ) * t) := by rw [Real.exp_add]; ring
    let s : Set ℝ := {t | ENNReal.ofReal t < R.val}
    have hs : MeasurableSet s := measurableSet_lt (by fun_prop) measurable_const
    let q : ℝ → ℝ := fun t => β.val * Real.exp (-β.val * t) * weight β B x 0 R ℓ t
    have hq (t : ℝ) : q t = s.indicator g t := by
      by_cases ht : ENNReal.ofReal t < R.val
      · rw [indicator_of_mem (show t ∈ s from ht)]
        simp only [q, weight, ht, ↓reduceIte, mul_one, g, H]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · rw [indicator_of_notMem (show t ∉ s from ht)]
        simp only [q, weight, ht, ↓reduceIte, mul_zero]
    have hqi : IntegrableOn q (Ioi 0) := by
      simpa only [show q = s.indicator g from funext hq] using hgi.indicator hs
    have hd : Measurable (fun t : ℝ => ENNReal.ofReal (β.val * Real.exp (-β.val * t))) := by
      fun_prop
    have hdn (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) :=
      mul_nonneg β.property.le (Real.exp_nonneg _)
    have hwi : Integrable (weight β B x 0 R ℓ) (reference β 0) := by
      change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).withDensity _)
      rw [integrable_withDensity_iff_integrable_smul' hd (by simp)]
      simpa only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul, IntegrableOn, q] using hqi
    have hi : (∫ t, weight β B x 0 R ℓ t ∂reference β 0) = ∫ t in Ioi 0, q t := by
      change (∫ t, weight β B x 0 R ℓ t ∂(volume.restrict (Ioi (0 : ℝ))).withDensity _) = _
      rw [integral_withDensity_eq_integral_toReal_smul hd (by simp)]
      simp only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul, q]
    -- Every allowed cutoff contains the positive interval (0,1).
    have hpos : 0 < ∫ t in Ioi 0, q t := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun t => mul_nonneg (hdn t) (weight_nonneg β B x 0 R ℓ t))) hqi).2
      have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support q ∩ Ioi 0 := by
        intro t ht
        refine ⟨?_, ht.1⟩
        have hcut : ENNReal.ofReal t < R.val :=
          (ENNReal.ofReal_lt_one.mpr ht.2).trans_le R.property
        rw [Function.mem_support, hq, indicator_of_mem (show t ∈ s from hcut)]
        exact (mul_pos β.property (Real.exp_pos _)).ne'
      exact lt_of_lt_of_le (by simp : 0 < volume (Ioo (0 : ℝ) 1)) (measure_mono hsub)
    refine ⟨hwi, ?_⟩
    rw [hi]
    exact mul_pos (by simpa only [normalization, Fin.val_zero, Nat.sub_zero, pow_one]
      using inv_pos.mpr β.property) hpos
  · change Integrable (weight β B x 1 R ℓ) (reference β 1) ∧
      0 < normalization β 1 * ∫ t, weight β B x 1 R ℓ t ∂reference β 1
    have hw0 : weight β B x 1 R ℓ 0 = Real.exp (β.val * B 1 x) := by
      simp only [weight, ENNReal.ofReal_zero, hR, ↓reduceIte, hamiltonian,
        show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero, zero_add, mul_one]
    have href : reference β 1 = Measure.dirac 0 := by
      simp only [reference, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [href]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, hw0]
    simpa only [normalization, Fin.val_one, Nat.sub_self, pow_zero, inv_one, one_mul]
      using Real.exp_pos (β.val * B 1 x)

/-- Convolution of an arbitrary polynomially bounded continuous environment
has the same growth exponent; pinned ZH-E6 §7.3, (4). -/
theorem mollified_environment_polynomial_bound (φ : ℝ → ℝ) (hφ : is_mollifier φ)
    (ε : PositiveReal) (B : Environment)
    (m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ i t, |B i t| ≤ m * (1 + |t| ^ (3 / 4 : ℝ)))
    (h : smoothing_domain φ ε B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i t,
      |mollifiedEnvironment φ ε ⟨B, h⟩ i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ)) := by
  let k : ℝ → ℝ := fun r => ε.val⁻¹ * φ (r / ε.val)
  obtain ⟨hkc, hk, _, _, _⟩ := mollifier_kernel_calculus φ hφ ε
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  -- The convolution only sees a bounded translation of each path.
  obtain ⟨R, hR, hs⟩ := hkc.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let D := m * (2 + 2 * R ^ (3 / 4 : ℝ))
  have hpR : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg hR.le _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨(∫ r, |k r|) * D, mul_nonneg (integral_nonneg (fun r => abs_nonneg (k r))) hD, ?_⟩
  intro i t
  have hpoint (r : ℝ) (hr : r ∈ tsupport k) :
      |B i (t - r) - B i (-r)| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) := by
    have hrR : |r| ≤ R := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs hr
    have hpr := Real.rpow_le_rpow (abs_nonneg r) hrR (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have hpt : 0 ≤ |t| ^ (3 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg t) _
    have hshift : |t - r| ^ (3 / 4 : ℝ) ≤ |t| ^ (3 / 4 : ℝ) + R ^ (3 / 4 : ℝ) :=
      (Real.rpow_le_rpow (abs_nonneg _) (abs_sub t r) (by norm_num)).trans
        ((Real.rpow_add_le_add_rpow (abs_nonneg t) (abs_nonneg r)
          (by norm_num) (by norm_num)).trans (add_le_add le_rfl hpr))
    have hpoly : (1 + |t - r| ^ (3 / 4 : ℝ)) + (1 + |r| ^ (3 / 4 : ℝ)) ≤
        (2 + 2 * R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ)) := by
      nlinarith only [hshift, hpr, hpt, mul_nonneg hpR hpt]
    calc
      _ ≤ |B i (t - r)| + |B i (-r)| := abs_sub _ _
      _ ≤ m * (1 + |t - r| ^ (3 / 4 : ℝ)) + m * (1 + |r| ^ (3 / 4 : ℝ)) := by
        simpa only [abs_neg] using add_le_add (hb i (t - r)) (hb i (-r))
      _ = m * ((1 + |t - r| ^ (3 / 4 : ℝ)) + (1 + |r| ^ (3 / 4 : ℝ))) := by ring
      _ ≤ m * ((2 + 2 * R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpoly hm
      _ = _ := by dsimp only [D]; ring
  -- Integrate the pointwise bound against the absolute kernel.
  have hbound (r : ℝ) :
      |k r * (B i (t - r) - B i (-r))| ≤ |k r| * (D * (1 + |t| ^ (3 / 4 : ℝ))) := by
    by_cases hr : r ∈ tsupport k
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpoint r hr) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hr, zero_mul, abs_zero, zero_mul]
  have hint := norm_integral_le_of_norm_le
    (f := fun r => k r * (B i (t - r) - B i (-r)))
    (hki.norm.mul_const (D * (1 + |t| ^ (3 / 4 : ℝ))))
    (Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hbound r)
  rw [integral_mul_const] at hint
  change |∫ r, k r * (B i (t - r) - B i (-r))| ≤ _
  simpa only [Real.norm_eq_abs, mul_assoc] using hint

/-- A deterministic polynomial bound produces the full integral domain,
including reconstructed scalar sections; pinned ZH-E6 §7.3, (5a), §7.6 after (18). -/
theorem model_domain_of_polynomial_provider (β : PositiveReal) (φ : ℝ → ℝ) (hφ : is_mollifier φ)
    (B : Environment) (hB : ∀ i, Continuous (B i)) (m : ℝ) (hm : 1 ≤ m)
    (hb : ∀ i t, |B i t| ≤ m * (1 + |t| ^ (3 / 4 : ℝ))) :
    model_domain β φ B := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  -- First apply exponential domination to the original continuous paths.
  refine ⟨hB, integral_domain_of_polynomial β B hB m hm0 hb, ?_⟩
  intro ε
  let paths : Fin 2 → C(ℝ, ℝ) := fun i => ⟨B i, hB i⟩
  have hc := continuous_mollification_provider φ hφ ε
  have h : smoothing_domain φ ε B := hc.1 paths
  refine ⟨h, ?_⟩
  -- The convolution integrals are continuous and retain polynomial growth.
  have hcont (i : Fin 2) : Continuous (mollifiedEnvironment φ ε ⟨B, h⟩ i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hc.2.2.2 paths i t).continuousAt
  obtain ⟨M, hM, hbound⟩ := mollified_environment_polynomial_bound φ hφ ε B m hm0 hb h
  -- Repeat the same tail and positivity argument at every positive scale.
  exact integral_domain_of_polynomial β _ hcont M hM hbound

end PathLaws.StationaryOneLevel
