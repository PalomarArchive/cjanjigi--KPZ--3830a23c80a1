module

public import Mathlib.Probability.Distributions.Gaussian.Real
import GaussianAnalysis.HeatKernel.Derivatives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Gaussian value and mean-value bounds for `eq:heatdiff` on a positive-time gap box. -/

@[expose] public section
namespace GaussianAnalysis
open ProbabilityTheory

/-- The Gaussian factor on a gap box: `e^{-(x-y)²/(2τ)} ≤ e^{K²/(2δ)} e^{-y²/(8T)}`. -/
private theorem exp_neg_sq_div_le {T K δ τ x y : ℝ} (hδ : 0 < δ)
    (hτ : τ ∈ Set.Icc δ (2 * T)) (hx : x ∈ Set.Icc (-K) K) :
    Real.exp (-(x - y) ^ 2 / (2 * τ)) ≤
      Real.exp (K ^ 2 / (2 * δ)) * Real.exp (-(y ^ 2 / (8 * T))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  obtain ⟨h1, h2⟩ := hτ
  have hτ0 : 0 < τ := hδ.trans_le h1
  have hx2 : x ^ 2 ≤ K ^ 2 := sq_le_sq' hx.1 hx.2
  have hq : y ^ 2 / 2 - x ^ 2 ≤ (x - y) ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]
  have e1 : -(x - y) ^ 2 / (2 * τ) ≤ -(y ^ 2 / 2 - x ^ 2) / (2 * τ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : -(y ^ 2 / 2 - x ^ 2) / (2 * τ) = x ^ 2 / (2 * τ) - y ^ 2 / (4 * τ) := by
    ring
  have e3 : x ^ 2 / (2 * τ) ≤ K ^ 2 / (2 * δ) :=
    calc x ^ 2 / (2 * τ) ≤ K ^ 2 / (2 * τ) := div_le_div_of_nonneg_right hx2 (by positivity)
      _ ≤ K ^ 2 / (2 * δ) :=
        div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) (by linarith)
  have e4 : y ^ 2 / (8 * T) ≤ y ^ 2 / (4 * τ) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
  linarith

/-- Polynomial absorption: `(1 + r)^N ≤ D e^{r²/(16T)}`. -/
private theorem one_add_pow_le_exp {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + (16 * T) ^ N * (Nat.factorial N : ℝ)) *
      Real.exp (r ^ 2 / (16 * T)) := by
  have hE1 : 1 ≤ Real.exp (r ^ 2 / (16 * T)) := Real.one_le_exp (by positivity)
  have hpow : (r ^ 2 / (16 * T)) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (r ^ 2 / (16 * T)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) N
  have hfac : 0 < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h2N : r ^ (2 * N) ≤ (16 * T) ^ N * (Nat.factorial N : ℝ) *
      Real.exp (r ^ 2 / (16 * T)) := by
    have h16 : 16 * T * (r ^ 2 / (16 * T)) = r ^ 2 := by field_simp
    have hrw : r ^ (2 * N) = (16 * T) ^ N * (r ^ 2 / (16 * T)) ^ N := by
      rw [← mul_pow, h16, ← pow_mul]
    rw [div_le_iff₀ hfac] at hpow
    rw [hrw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsplit : (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ (2 * N)) := by
    rcases le_total r 1 with h | h
    · have h0 : 0 ≤ r ^ (2 * N) := by positivity
      calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ 2 ^ N * (1 + r ^ (2 * N)) := le_mul_of_one_le_right (by positivity) (by linarith)
    · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * r ^ N := mul_pow 2 r N
        _ ≤ 2 ^ N * r ^ (2 * N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by positivity)
        _ ≤ 2 ^ N * (1 + r ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ (2 * N)) := hsplit
    _ ≤ 2 ^ N * (Real.exp (r ^ 2 / (16 * T)) +
          (16 * T) ^ N * (Nat.factorial N : ℝ) * Real.exp (r ^ 2 / (16 * T))) :=
        mul_le_mul_of_nonneg_left (add_le_add hE1 h2N) (by positivity)
    _ = 2 ^ N * (1 + (16 * T) ^ N * (Nat.factorial N : ℝ)) *
          Real.exp (r ^ 2 / (16 * T)) := by ring

/-- Bound the coefficients of the time and space derivatives in `eq:heatdiff`. -/
private theorem gaussian_derivative_coefficients_le {K δ τ x y : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hτ : δ ≤ τ) (hx : x ∈ Set.Icc (-K) K) :
    |(x - y) ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)| ≤
      ((K + 1) ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ) + (K + 1) / δ) * (1 + |y|) ^ 2 ∧
    |-(x - y) / τ| ≤
      ((K + 1) ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ) + (K + 1) / δ) * (1 + |y|) ^ 2 := by
  have hτ0 : 0 < τ := hδ.trans_le hτ
  have hxy : |x - y| ≤ (K + 1) * (1 + |y|) := by
    calc |x - y| ≤ |x| + |y| := abs_sub _ _
      _ ≤ K + |y| := add_le_add (abs_le.mpr hx) le_rfl
      _ ≤ (K + 1) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hP : 1 ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg y])
  have hxy2 : (x - y) ^ 2 ≤ (K + 1) ^ 2 * (1 + |y|) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  have ht : (x - y) ^ 2 / (2 * τ ^ 2) ≤
      (K + 1) ^ 2 / (2 * δ ^ 2) * (1 + |y|) ^ 2 := by
    calc _ ≤ ((K + 1) ^ 2 * (1 + |y|) ^ 2) / (2 * δ ^ 2) :=
          div_le_div₀ (by positivity) hxy2 (by positivity) (by nlinarith)
      _ = _ := by ring
  have hi : 1 / (2 * τ) ≤ 1 / (2 * δ) * (1 + |y|) ^ 2 := by
    calc _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP
  have hx' : |-(x - y) / τ| ≤ (K + 1) / δ * (1 + |y|) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hτ0]
    calc _ ≤ ((K + 1) * (1 + |y|)) / δ :=
          div_le_div₀ (by positivity) hxy hδ hτ
      _ ≤ ((K + 1) * (1 + |y|) ^ 2) / δ := by
          gcongr
          nlinarith [abs_nonneg y]
      _ = _ := by ring
  have ht0 : 0 ≤ (K + 1) ^ 2 / (2 * δ ^ 2) := by positivity
  have hi0 : 0 ≤ 1 / (2 * δ) := by positivity
  have hx0 : 0 ≤ (K + 1) / δ := by positivity
  constructor
  · have h := abs_sub ((x - y) ^ 2 / (2 * τ ^ 2)) (1 / (2 * τ))
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (x - y)) (by positivity)),
      abs_of_pos (one_div_pos.mpr (by positivity : 0 < 2 * τ))] at h
    nlinarith [mul_nonneg hx0 (sq_nonneg (1 + |y|))]
  · nlinarith [mul_nonneg ht0 (sq_nonneg (1 + |y|)),
      mul_nonneg hi0 (sq_nonneg (1 + |y|))]

/-- Gaussian value and increment bounds used in `eq:heatdiff` and `prop:IC:Holder`.
The constant is uniform on the gap box and absorbs any prescribed polynomial weight. -/
theorem gaussianPDFReal_gap_box_bounds (T K δ : ℝ) (hT : 0 < T) (hK : 0 < K)
    (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ₁ τ₂ x₁ x₂ y : ℝ,
      ∀ (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂),
      τ₁ ∈ Set.Icc δ (2 * T) → τ₂ ∈ Set.Icc δ (2 * T) →
      x₁ ∈ Set.Icc (-K) K → x₂ ∈ Set.Icc (-K) K →
      (1 + |y| ^ n) * |gaussianPDFReal 0 (NNReal.mk τ₁ hτ₁) (x₁ - y)| ≤
        C * Real.exp (-(y ^ 2 / (16 * T))) ∧
      (1 + |y| ^ n) *
          |gaussianPDFReal 0 (NNReal.mk τ₁ hτ₁) (x₁ - y) -
            gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₂ - y)| ≤
        C * Real.exp (-(y ^ 2 / (16 * T))) * (|τ₁ - τ₂| + |x₁ - x₂|) := by
  -- constants
  set m := Real.sqrt (2 * Real.pi * δ) with hm_def
  have hm : 0 < m := by rw [hm_def]; exact Real.sqrt_pos.2 (by positivity)
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  set E0 := Real.exp (K ^ 2 / (2 * δ)) with hE0
  have hE00 : 0 < E0 := by rw [hE0]; exact Real.exp_pos _
  set Q := (K + 1) ^ 2 / (2 * δ ^ 2) + 1 / (2 * δ) + (K + 1) / δ with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set D := 2 ^ (n + 2) * (1 + (16 * T) ^ (n + 2) * (Nat.factorial (n + 2) : ℝ)) with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  set L := m⁻¹ * Q with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨2 * (L + m⁻¹) * E0 * D, by positivity, ?_⟩
  intro τ₁ τ₂ x₁ x₂ y hτ₁ hτ₂ h1 h2 hx1 hx2
  have hg : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (u : ℝ), gaussianPDFReal 0 (NNReal.mk τ hτ) u =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-u ^ 2 / (2 * τ)) := by
    intro τ hτ u
    simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero]
  rw [hg τ₁ hτ₁, hg τ₂ hτ₂]
  have hr0 : 0 ≤ |y| := abs_nonneg y
  have hry : |y| ^ 2 = y ^ 2 := sq_abs y
  -- the inverse square roots
  have hc : ∀ τ : ℝ, δ ≤ τ → (Real.sqrt (2 * Real.pi * τ))⁻¹ ≤ m⁻¹ := fun τ hτ => by
    rw [hm_def]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hc0 : ∀ τ : ℝ, 0 ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ := fun τ => by positivity
  -- the Gaussian factors
  set G := E0 * Real.exp (-(y ^ 2 / (8 * T))) with hG
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hE₁le : Real.exp (-(x₁ - y) ^ 2 / (2 * τ₁)) ≤ G := by
    rw [hG, hE0]; exact exp_neg_sq_div_le hδ h1 hx1
  have hE₁0 : 0 ≤ Real.exp (-(x₁ - y) ^ 2 / (2 * τ₁)) := (Real.exp_pos _).le
  -- the polynomial weight and its absorption
  have h1r : 1 ≤ 1 + |y| := by linarith
  have hw : 1 + |y| ^ n ≤ 2 * (1 + |y|) ^ n := by
    have hpn : |y| ^ n ≤ (1 + |y|) ^ n := pow_le_pow_left₀ hr0 (by linarith) n
    have h1n : 1 ≤ (1 + |y|) ^ n := one_le_pow₀ h1r
    linarith
  have hn2 : (1 + |y|) ^ n ≤ (1 + |y|) ^ (n + 2) := pow_le_pow_right₀ h1r (by omega)
  have habs : (1 + |y|) ^ (n + 2) * G ≤ E0 * D * Real.exp (-(y ^ 2 / (16 * T))) := by
    have hp := one_add_pow_le_exp hT hr0 (n + 2)
    rw [hry, ← hD] at hp
    have hsplit : Real.exp (-(y ^ 2 / (16 * T))) =
        Real.exp (y ^ 2 / (16 * T)) * Real.exp (-(y ^ 2 / (8 * T))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, hG]
    calc (1 + |y|) ^ (n + 2) * (E0 * Real.exp (-(y ^ 2 / (8 * T))))
        = E0 * ((1 + |y|) ^ (n + 2) * Real.exp (-(y ^ 2 / (8 * T)))) := by ring
      _ ≤ E0 * ((D * Real.exp (y ^ 2 / (16 * T))) * Real.exp (-(y ^ 2 / (8 * T)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
          hE00.le
      _ = E0 * D * (Real.exp (y ^ 2 / (16 * T)) * Real.exp (-(y ^ 2 / (8 * T)))) := by ring
  have hCcmp : ∀ A : ℝ, A ≤ L + m⁻¹ →
      2 * A * (E0 * D * Real.exp (-(y ^ 2 / (16 * T)))) ≤
        2 * (L + m⁻¹) * E0 * D * Real.exp (-(y ^ 2 / (16 * T))) := by
    intro A hA
    have hX : 0 ≤ E0 * D * Real.exp (-(y ^ 2 / (16 * T))) := by positivity
    calc 2 * A * (E0 * D * Real.exp (-(y ^ 2 / (16 * T))))
        ≤ 2 * (L + m⁻¹) * (E0 * D * Real.exp (-(y ^ 2 / (16 * T)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA two_pos.le) hX
      _ = 2 * (L + m⁻¹) * E0 * D * Real.exp (-(y ^ 2 / (16 * T))) := by ring
  refine ⟨?_, ?_⟩
  · -- the value bound
    rw [abs_of_nonneg (mul_nonneg (hc0 τ₁) hE₁0)]
    have hw' : 1 + |y| ^ n ≤ 2 * (1 + |y|) ^ (n + 2) := by linarith
    calc (1 + |y| ^ n) * ((Real.sqrt (2 * Real.pi * τ₁))⁻¹ * Real.exp (-(x₁ - y) ^ 2 / (2 * τ₁)))
        ≤ (2 * (1 + |y|) ^ (n + 2)) * (m⁻¹ * G) :=
          mul_le_mul hw' (mul_le_mul (hc τ₁ h1.1) hE₁le hE₁0 hmi.le)
            (mul_nonneg (hc0 τ₁) hE₁0) (by positivity)
      _ = 2 * m⁻¹ * ((1 + |y|) ^ (n + 2) * G) := by ring
      _ ≤ 2 * m⁻¹ * (E0 * D * Real.exp (-(y ^ 2 / (16 * T)))) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ 2 * (L + m⁻¹) * E0 * D * Real.exp (-(y ^ 2 / (16 * T))) :=
          hCcmp _ (by linarith)
  · -- the difference bound
    set Δ := |τ₁ - τ₂| + |x₁ - x₂| with hΔ
    have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
    -- `eq:heatdiff`: bound both derivatives on their intervals before applying mean value.
    have hvalue : ∀ (τ a : ℝ) (hτ : 0 ≤ τ), τ ∈ Set.Icc δ (2 * T) →
        a ∈ Set.Icc (-K) K →
        |gaussianPDFReal 0 (NNReal.mk τ hτ) (a - y)| ≤ m⁻¹ * G := by
      intro τ a hτ ht ha
      rw [hg, abs_of_nonneg (mul_nonneg (hc0 τ) (Real.exp_pos _).le)]
      apply mul_le_mul (hc τ ht.1) _ (Real.exp_pos _).le hmi.le
      rw [hG, hE0]
      exact exp_neg_sq_div_le hδ ht ha
    have hderiv : ∀ (τ a : ℝ) (hτ : 0 ≤ τ), τ ∈ Set.Icc δ (2 * T) →
        a ∈ Set.Icc (-K) K →
        |((a - y) ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)) *
          gaussianPDFReal 0 (NNReal.mk τ hτ) (a - y)| ≤ L * (1 + |y|) ^ 2 * G ∧
        |(-(a - y) / τ) * gaussianPDFReal 0 (NNReal.mk τ hτ) (a - y)| ≤
          L * (1 + |y|) ^ 2 * G := by
      intro τ a hτ ht ha
      obtain ⟨htime, hspace⟩ := gaussian_derivative_coefficients_le (y := y) hK.le hδ ht.1 ha
      rw [← hQ] at htime hspace
      have hb := hvalue τ a hτ ht ha
      constructor
      · rw [abs_mul]
        calc _ ≤ (Q * (1 + |y|) ^ 2) * (m⁻¹ * G) :=
              mul_le_mul htime hb (abs_nonneg _) (by positivity)
          _ = _ := by rw [hL]; ring
      · rw [abs_mul]
        calc _ ≤ (Q * (1 + |y|) ^ 2) * (m⁻¹ * G) :=
              mul_le_mul hspace hb (abs_nonneg _) (by positivity)
          _ = _ := by rw [hL]; ring
    have htime : |gaussianPDFReal 0 (NNReal.mk τ₁ hτ₁) (x₁ - y) -
        gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₁ - y)| ≤
        L * (1 + |y|) ^ 2 * G * |τ₁ - τ₂| := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(x₁ - y) ^ 2 / (2 * t)))
        (f' := fun t => ((x₁ - y) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) *
          ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x₁ - y) ^ 2 / (2 * t))))
        (fun t ht => by
          simpa only [gaussianPDFReal, NNReal.coe_mk, sub_zero] using
            (hasDerivAt_gaussianPDFReal_time (hδ.trans_le ht.1) (x₁ - y)).hasDerivWithinAt
              (s := Set.Icc δ (2 * T)))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          simpa only [gaussianPDFReal, NNReal.coe_mk, sub_zero] using
            (hderiv t x₁ (hδ.trans_le ht.1).le ht hx1).1)
        (convex_Icc δ (2 * T)) h2 h1
      simpa only [Real.norm_eq_abs, ← hg τ₁ hτ₁, ← hg τ₂ hτ₂] using h
    have hspace : |gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₁ - y) -
        gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₂ - y)| ≤
        L * (1 + |y|) ^ 2 * G * |x₁ - x₂| := by
      have hτ₂pos : 0 < τ₂ := hδ.trans_le h2.1
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun a (_ : a ∈ Set.Icc (-K) K) =>
          (hasDerivAt_gaussianPDFReal_space hτ₂pos a y).hasDerivWithinAt)
        (fun a ha => by
          rw [Real.norm_eq_abs]
          exact (hderiv τ₂ a hτ₂pos.le h2 ha).2)
        (convex_Icc (-K) K) hx2 hx1
      exact h
    -- Split the increment into a time change followed by a spatial change.
    have hdiff : |(Real.sqrt (2 * Real.pi * τ₁))⁻¹ * Real.exp (-(x₁ - y) ^ 2 / (2 * τ₁)) -
        (Real.sqrt (2 * Real.pi * τ₂))⁻¹ * Real.exp (-(x₂ - y) ^ 2 / (2 * τ₂))| ≤
        L * (1 + |y|) ^ 2 * Δ * G := by
      rw [← hg τ₁ hτ₁, ← hg τ₂ hτ₂]
      calc _ ≤ |gaussianPDFReal 0 (NNReal.mk τ₁ hτ₁) (x₁ - y) -
            gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₁ - y)| +
            |gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₁ - y) -
              gaussianPDFReal 0 (NNReal.mk τ₂ hτ₂) (x₂ - y)| := abs_sub_le _ _ _
        _ ≤ L * (1 + |y|) ^ 2 * G * |τ₁ - τ₂| +
            L * (1 + |y|) ^ 2 * G * |x₁ - x₂| := add_le_add htime hspace
        _ = _ := by rw [hΔ]; ring
    calc (1 + |y| ^ n) *
          |(Real.sqrt (2 * Real.pi * τ₁))⁻¹ * Real.exp (-(x₁ - y) ^ 2 / (2 * τ₁)) -
            (Real.sqrt (2 * Real.pi * τ₂))⁻¹ * Real.exp (-(x₂ - y) ^ 2 / (2 * τ₂))|
        ≤ (2 * (1 + |y|) ^ n) * (L * (1 + |y|) ^ 2 * Δ * G) :=
          mul_le_mul hw hdiff (abs_nonneg _) (by positivity)
      _ = 2 * L * Δ * ((1 + |y|) ^ (n + 2) * G) := by ring
      _ ≤ 2 * L * Δ * (E0 * D * Real.exp (-(y ^ 2 / (16 * T)))) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 2 * L * (E0 * D * Real.exp (-(y ^ 2 / (16 * T)))) * Δ := by ring
      _ ≤ 2 * (L + m⁻¹) * E0 * D * Real.exp (-(y ^ 2 / (16 * T))) * Δ :=
          mul_le_mul_of_nonneg_right (hCcmp L (by linarith)) hΔ0
      _ = 2 * (L + m⁻¹) * E0 * D * Real.exp (-(y ^ 2 / (16 * T))) *
            (|τ₁ - τ₂| + |x₁ - x₂|) := by rw [hΔ]

end GaussianAnalysis
end
