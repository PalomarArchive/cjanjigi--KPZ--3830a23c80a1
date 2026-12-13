module
public import GreensCDRP.Continuity.CoordinateTimeBounds

/-!
# CDRP endpoint laws and coordinate bookkeeping

L15, amended 2026-12-08: the coordinate decomposition in `prop:nogapbd` and
`prop:rncont` uses the printed time coefficient and radius-free space and temperature bounds.
-/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace GreensCDRP.CoordinateBounds
universe u

/-- A diagonal comparison is dominated by the split time-plus-space form. (`prop:nogapbd`, amended L15). -/
lemma diag_real {p c d b G H m Z : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H) (hm : 0 ≤ m) (hZ : 0 ≤ Z) :
    2 ^ p * c * b * G * H * m ≤ 2 ^ (p - 1) * (2 ^ p * c * b * G * H * m + d * b * Z) := by
  have h1 : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have e0 : 0 ≤ 2 ^ p * c * b * G * H * m := by positivity
  have e1 : 2 ^ p * c * b * G * H * m ≤ 2 ^ (p - 1) * (2 ^ p * c * b * G * H * m) :=
    le_mul_of_one_le_left e0 h1
  have e2 : 0 ≤ 2 ^ (p - 1) * (d * b * Z) := by positivity
  rw [mul_add]
  linarith

/-- The triangle constant dominates 2 (`prop:nogapbd`, amended L15). -/
lemma two_rpow_ge {p : ℝ} (hp : 1 ≤ p) : (2 : ℝ) ≤ 2 ^ p := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp

/-- The factor for half the time gap is a constant times the full gap factor (`prop:nogapbd`, amended L15). -/
lemma half_gap_le {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    (δ / 2) ^ (-3 * p / 2) ≤ (2 ^ p) ^ 2 * δ ^ (-3 * p / 2) := by
  have e1 : (δ / 2) ^ (-3 * p / 2) = δ ^ (-3 * p / 2) * 2 ^ (3 * p / 2) := by
    rw [Real.div_rpow hδ.le (by norm_num), show -3 * p / 2 = -(3 * p / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have e2 : (2 : ℝ) ^ (3 * p / 2) ≤ (2 ^ p) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  rw [e1, mul_comm (((2 : ℝ) ^ p) ^ 2)]
  exact mul_le_mul_of_nonneg_left e2 (by positivity)

/-- A time separation at least half the gap controls the far-endpoint contribution (`prop:nogapbd`, amended L15). -/
lemma far_real {p δ a : ℝ} (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : δ / 2 ≤ a) :
    1 ≤ 2 ^ p * (δ ^ (-3 * p / 2) * a ^ (p / 4)) := by
  have h1 : (δ / 2) ^ (p / 4) ≤ a ^ (p / 4) := Real.rpow_le_rpow (by positivity) ha (by positivity)
  have h2 : (δ / 2) ^ (p / 4) = δ ^ (p / 4) / 2 ^ (p / 4) := Real.div_rpow hδ0.le (by norm_num) _
  have h3 : δ ^ (-3 * p / 2) * δ ^ (p / 4) = δ ^ (-3 * p / 2 + p / 4) :=
    (Real.rpow_add hδ0 _ _).symm
  have h4 : 1 ≤ δ ^ (-3 * p / 2 + p / 4) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1.le (by linarith)
  have h5 : (2 : ℝ) ^ (p / 4) ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h6 : (1 : ℝ) ≤ 2 ^ p / 2 ^ (p / 4) := (one_le_div (by positivity)).mpr h5
  calc (1 : ℝ) ≤ (2 ^ p / 2 ^ (p / 4)) * δ ^ (-3 * p / 2 + p / 4) :=
        one_le_mul_of_one_le_of_one_le h6 h4
    _ = 2 ^ p * (δ ^ (-3 * p / 2) * (δ ^ (p / 4) / 2 ^ (p / 4))) := by rw [← h3]; ring
    _ ≤ 2 ^ p * (δ ^ (-3 * p / 2) * a ^ (p / 4)) := by rw [← h2]; gcongr

/-- The common triangle constant dominates each smaller constant (`prop:nogapbd`, amended L15). -/
lemma kappa_le {κ : ℝ} (hκ : 2 ≤ κ) (n : ℕ) (hn : n ≤ 5) (q : ℝ) (hq : 1 ≤ q) :
    κ ^ n / q ≤ κ ^ 5 := by
  have h1 : 1 ≤ κ := by linarith
  have h2 : κ ^ n ≤ κ ^ 5 := pow_le_pow_right₀ h1 hn
  have h3 : κ ^ n / q ≤ κ ^ n := div_le_self (by positivity) hq
  linarith

/-- Overlapping intervals, clause 1 (time and space terms kept apart). (`prop:nogapbd`, amended L15). -/
lemma overlapping_interval_coefficients_le {p c d b G H S Y U X : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H) (hS : 0 ≤ S) (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hX : 0 ≤ X) :
    2 ^ (p - 1) * (2 ^ (p - 1) * (2 ^ p * c * b * G * H * S + d * b * Y) +
        2 ^ (p - 1) * (2 ^ p * c * b * G * H * U + d * b * X)) ≤
      (2 ^ p) ^ 5 * (c + d) * b * (G * H * (S + U) + Y + X) := by
  rw [Real.rpow_sub_one two_ne_zero p]
  have hκ : (2 : ℝ) ≤ 2 ^ p := two_rpow_ge hp
  have k3 := kappa_le hκ 3 (by norm_num) 4 (by norm_num)
  have k2 := kappa_le hκ 2 (by norm_num) 4 (by norm_num)
  have hc' : (2 ^ p) ^ 3 / 4 * c ≤ (2 ^ p) ^ 5 * (c + d) :=
    mul_le_mul k3 (by linarith) hc (by positivity)
  have hd' : (2 ^ p) ^ 2 / 4 * d ≤ (2 ^ p) ^ 5 * (c + d) :=
    mul_le_mul k2 (by linarith) hd (by positivity)
  calc _ = (2 ^ p) ^ 3 / 4 * c * (b * G * H * (S + U)) +
        (2 ^ p) ^ 2 / 4 * d * (b * (Y + X)) := by ring
    _ ≤ (2 ^ p) ^ 5 * (c + d) * (b * G * H * (S + U)) +
        (2 ^ p) ^ 5 * (c + d) * (b * (Y + X)) :=
        add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
          (mul_le_mul_of_nonneg_right hd' (by positivity))
    _ = _ := by ring

/-- Disjoint intervals, clause 1 (time and space terms kept apart). (`prop:nogapbd`, amended L15). -/
lemma disjoint_interval_coefficients_le {p c d b G H S Y U X m₁ m₂ : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H) (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (h₁ : m₁ ≤ S) (h₂ : m₂ ≤ U) :
    2 ^ (p - 1) * (2 ^ p * c * b * G * H * m₁ + 2 ^ p * c * b * G * H * m₂) ≤
      (2 ^ p) ^ 5 * (c + d) * b * (G * H * (S + U) + Y + X) := by
  rw [Real.rpow_sub_one two_ne_zero p]
  have hκ : (2 : ℝ) ≤ 2 ^ p := two_rpow_ge hp
  have k2 := kappa_le hκ 2 (by norm_num) 2 (by norm_num)
  have hc' : (2 ^ p) ^ 2 / 2 * c ≤ (2 ^ p) ^ 5 * (c + d) :=
    mul_le_mul k2 (by linarith) hc (by positivity)
  have hm : b * G * H * (m₁ + m₂) ≤ b * G * H * (S + U) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ = (2 ^ p) ^ 2 / 2 * c * (b * G * H * (m₁ + m₂)) := by ring
    _ ≤ (2 ^ p) ^ 5 * (c + d) * (b * G * H * (S + U)) :=
        mul_le_mul hc' hm (by positivity) (by positivity)
    _ ≤ (2 ^ p) ^ 5 * (c + d) * (b * G * H * (S + U)) +
        (2 ^ p) ^ 5 * (c + d) * (b * (Y + X)) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- Close starts, clause 2 (time and space terms kept apart). (`prop:nogapbd`, amended L15). -/
lemma close_start_coefficients_le {p c d b E Δ G H S Y U X : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hΔ : 1 ≤ Δ) (hEΔ : E ≤ (2 ^ p) ^ 2 * Δ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hS : 0 ≤ S) (hY : 0 ≤ Y) (hU : 0 ≤ U) (hX : 0 ≤ X) :
    2 ^ (p - 1) * (2 ^ (p - 1) * (2 ^ p * c * b * E * G * H * S + d * b * Y) +
        2 ^ (p - 1) * (2 ^ p * c * b * E * G * H * U + d * b * X)) ≤
      (2 ^ p) ^ 5 * (c + d) * b * Δ * (G * H * (S + U) + Y + X) := by
  rw [Real.rpow_sub_one two_ne_zero p]
  have hκ : (2 : ℝ) ≤ 2 ^ p := two_rpow_ge hp
  have k5 := kappa_le hκ 5 le_rfl 4 (by norm_num)
  have k2 := kappa_le hκ 2 (by norm_num) 4 (by norm_num)
  have hΔ0 : 0 ≤ Δ := by linarith
  have hc' : (2 ^ p) ^ 3 / 4 * c * E ≤ (2 ^ p) ^ 5 * (c + d) * Δ := by
    calc (2 ^ p) ^ 3 / 4 * c * E ≤ (2 ^ p) ^ 3 / 4 * c * ((2 ^ p) ^ 2 * Δ) :=
          mul_le_mul_of_nonneg_left hEΔ (by positivity)
      _ = (2 ^ p) ^ 5 / 4 * c * Δ := by ring
      _ ≤ (2 ^ p) ^ 5 * (c + d) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul k5 (by linarith) hc (by positivity)) hΔ0
  have hd' : (2 ^ p) ^ 2 / 4 * d ≤ (2 ^ p) ^ 5 * (c + d) * Δ := by
    calc (2 ^ p) ^ 2 / 4 * d ≤ (2 ^ p) ^ 5 * (c + d) * 1 := by
          rw [mul_one]; exact mul_le_mul k2 (by linarith) hd (by positivity)
      _ ≤ (2 ^ p) ^ 5 * (c + d) * Δ := mul_le_mul_of_nonneg_left hΔ (by positivity)
  calc _ = (2 ^ p) ^ 3 / 4 * c * E * (b * G * H * (S + U)) +
        (2 ^ p) ^ 2 / 4 * d * (b * (Y + X)) := by ring
    _ ≤ (2 ^ p) ^ 5 * (c + d) * Δ * (b * G * H * (S + U)) +
        (2 ^ p) ^ 5 * (c + d) * Δ * (b * (Y + X)) :=
        add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
          (mul_le_mul_of_nonneg_right hd' (by positivity))
    _ = _ := by ring

/-- Far starts, clause 2: both endpoints are compared with `1`; only time terms appear. (`prop:nogapbd`, amended L15). -/
lemma far_start_coefficients_le {p c d b Δ G H S Y U X : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hH : 0 ≤ H) (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hfar : 1 ≤ 2 ^ p * (Δ * S)) :
    2 ^ (p - 1) * (2 ^ p * c * b * G * H + 2 ^ p * c * b * G * H) ≤
      (2 ^ p) ^ 5 * (c + d) * b * Δ * (G * H * (S + U) + Y + X) := by
  rw [Real.rpow_sub_one two_ne_zero p]
  have hκ : (2 : ℝ) ≤ 2 ^ p := two_rpow_ge hp
  have k3 := kappa_le hκ 3 (by norm_num) 1 le_rfl
  have hc' : (2 ^ p) ^ 3 / 1 * c ≤ (2 ^ p) ^ 5 * (c + d) :=
    mul_le_mul k3 (by linarith) hc (by positivity)
  have hSU : Δ * S ≤ Δ * (S + U) := mul_le_mul_of_nonneg_left (by linarith) hΔ
  calc _ = (2 ^ p) ^ 2 * c * b * G * H := by ring
    _ ≤ (2 ^ p) ^ 2 * c * b * G * H * (2 ^ p * (Δ * S)) :=
        le_mul_of_one_le_right (by positivity) hfar
    _ = (2 ^ p) ^ 3 / 1 * c * (b * G * H * (Δ * S)) := by ring
    _ ≤ (2 ^ p) ^ 5 * (c + d) * (b * G * H * (Δ * (S + U))) :=
        mul_le_mul hc' (mul_le_mul_of_nonneg_left hSU (by positivity)) (by positivity)
          (by positivity)
    _ ≤ (2 ^ p) ^ 5 * (c + d) * (b * G * H * (Δ * (S + U))) +
        (2 ^ p) ^ 5 * (c + d) * (b * Δ * (Y + X)) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- Bound a root CDRP increment by a time move at `z`, followed by a space move at `r'`,
keeping the space coefficient free of the radius (`lem:thmoment`, `lem:xymoment`,
and the coordinate decomposition in `prop:nogapbd`). -/
lemma root_incr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ} (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K r r' z z' : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hr : 0 ≤ r) (hrT : r ≤ T)
    (hr' : 0 ≤ r') (hr'T : r' ≤ T) (hz : |z| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β 0 0 r z ω - V β 0 0 r' z' ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * T ^ p * K ^ p *
        |r - r'| ^ (p / 14) + d * |β| ^ p * |z - z'| ^ (p / 2))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ / 2 ≤ r → δ / 2 ≤ r' →
      ∫⁻ ω, ENNReal.ofReal |V β 0 0 r z ω - V β 0 0 r' z' ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * (δ / 2) ^ (-3 * p / 2) *
          T ^ p * K ^ p * |r - r'| ^ (p / 4) + d * |β| ^ p * |z - z'| ^ (p / 2))) *
            env P V p β T) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hsp : ∫⁻ ω, ENNReal.ofReal |V β 0 0 r' z ω - V β 0 0 r' z' ω| ^ p ∂P ≤
      ENNReal.ofReal (d * |β| ^ p * |z - z'| ^ (p / 2)) * env P V p β T := by
    have h := hspace β r' z' z hr'
    rw [abs_sub_comm z' z] at h
    exact h.trans (by gcongr; exact env_mono P V p β hr'T)
  have htime : (∫⁻ ω, ENNReal.ofReal |V β 0 0 r z ω - V β 0 0 r' z ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p * |r - r'| ^ (p / 14)) *
          env P V p β T) ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ / 2 ≤ r → δ / 2 ≤ r' →
        ∫⁻ ω, ENNReal.ofReal |V β 0 0 r z ω - V β 0 0 r' z ω| ^ p ∂P ≤
          ENNReal.ofReal (2 ^ p * c * |β| ^ p * (δ / 2) ^ (-3 * p / 2) * T ^ p *
            K ^ p * |r - r'| ^ (p / 4)) * env P V p β T) := by
    rcases le_total r' r with hrr | hrr
    · obtain ⟨h1, -, h3⟩ := root_time hp hc htime β T K r' r z hT hK hr' hrr hrT hz
      rw [abs_of_nonneg (sub_nonneg.mpr hrr)]
      exact ⟨h1, fun δ hδ _ h2 => h3 δ hδ h2⟩
    · obtain ⟨h1, -, h3⟩ := root_time hp hc htime β T K r r' z hT hK hr hrr hr'T hz
      rw [abs_sub_comm r r', abs_of_nonneg (sub_nonneg.mpr hrr)]
      exact ⟨(lintegral_abs_sub_comm _ _ _ _).trans_le h1,
        fun δ hδ h2 _ => (lintegral_abs_sub_comm _ _ _ _).trans_le (h3 δ hδ h2)⟩
  refine ⟨?_, fun δ hδ h1 h2 => ?_⟩
  · exact tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) htime.1 hsp
  · have hδ0 : 0 < δ := hδ.1
    exact tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity)
      (htime.2 δ hδ h1 h2) hsp

/-! ### Laws of the five-variable family (`prop:nogapbd`, amended L15). -/

/-- Replacing endpoint coordinates by equal coordinates preserves the normalized chaos-sum
relation used in the covariance reduction (`eq:rnchaos`, `prop:nogapbd`). -/
lemma hcs_of_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {β : ℝ} {U : Lp ℝ 2 P} {s y t x s' y' t' x' : ℝ}
    (hs : s = s') (hy : y = y') (ht : t = t') (hx : x = x')
    (h : HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) U) :
    HasChaosSeriesSum P I β (fun k q => rhoK k s' y' t' x' q / heat (t' - s') (x' - y')) U := by
  subst hs hy ht hx
  exact h

/-- The centered chaos representative vanishes on the time diagonal (`prop:nogapbd`, amended L15). -/
lemma diag_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} (hV : FamHyp P I V) (β t y x : ℝ) :
    ∀ᵐ ω ∂P, V β t y t x ω = 0 := by
  have h0 := (normalized_chaos_diagonal_ae_eq_one P I t y x β (V β t y t x)
    (hV β t y t x le_rfl)).1
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  rw [h0]
  exact hω

/-- Its positive-order diagonal moment is zero (`prop:nogapbd`, amended L15). -/
lemma lintegral_diag_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} (hV : FamHyp P I V) {p : ℝ} (hp : 0 < p)
    (β t y x : ℝ) : ∫⁻ ω, ENNReal.ofReal |V β t y t x ω| ^ p ∂P = 0 := by
  calc ∫⁻ ω, ENNReal.ofReal |V β t y t x ω| ^ p ∂P = ∫⁻ _, (0 : ℝ≥0∞) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [diag_zero hV β t y x] with ω hω
        rw [hω, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]
    _ = 0 := lintegral_zero

/-- A diagonal left endpoint reduces an increment to a one-point moment (`prop:nogapbd`, amended L15). -/
lemma lintegral_diag_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} (hV : FamHyp P I V) (p β t y x : ℝ) (g : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal |V β t y t x ω - g ω| ^ p ∂P = ∫⁻ ω, ENNReal.ofReal |g ω| ^ p ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [diag_zero hV β t y x] with ω hω
  rw [hω, zero_sub, abs_neg]

/-- A diagonal right endpoint reduces an increment to a one-point moment (`prop:nogapbd`, amended L15). -/
lemma lintegral_diag_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} (hV : FamHyp P I V) (p β t y x : ℝ) (g : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal |g ω - V β t y t x ω| ^ p ∂P = ∫⁻ ω, ENNReal.ofReal |g ω| ^ p ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [diag_zero hV β t y x] with ω hω
  rw [hω, sub_zero]

/-- One point: the law of `V(s, y, t, x)` is that of the root sum at `(t - s, 0)` (law_L6). (`prop:nogapbd`, amended L15). -/
lemma one_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (p β s y t x : ℝ) (hst : s < t) :
    ∫⁻ ω, ENNReal.ofReal |V β s y t x ω| ^ p ∂P =
      ∫⁻ ω, ENNReal.ofReal |V β 0 0 (t - s) 0 ω| ^ p ∂P := by
  have h0 : HasChaosSeriesSum P I β (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0)
      (V β 0 0 (t - s) 0) := by
    simpa only [sub_zero] using hV β 0 0 (t - s) 0 (by linarith)
  have hid := normalized_chaos_root_identDistrib P W I s y t x β (V β s y t x)
    (V β 0 0 (t - s) 0) hW (fun k _ => hI k) hst (hV β s y t x hst.le) h0
  have hu : Measurable fun z : ℝ => ENNReal.ofReal |z - 1| ^ p :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (measurable_id.sub_const 1))).pow_const p
  have h := (hid.comp hu).lintegral_eq
  simpa only [Function.comp_apply, add_sub_cancel_left] using h

/-- Two points with a common start: the shift law (law_L5) moves them to the root family. (`prop:nogapbd`, amended L15). -/
lemma end_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (p β s y t x t' x' : ℝ) (ht : s < t) (ht' : s < t') :
    ∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s y t' x' ω| ^ p ∂P =
      ∫⁻ ω, ENNReal.ofReal |V β 0 0 (t - s) (x - y) ω - V β 0 0 (t' - s) (x' - y) ω| ^ p ∂P := by
  have k0 : HasChaosSeriesSum P I β (fun k q => rhoK k (s + -s) (y + -y) (t + -s) (x + -y) q /
      heat ((t + -s) - (s + -s)) ((x + -y) - (y + -y))) (V β 0 0 (t - s) (x - y)) :=
    hcs_of_eq (by ring) (by ring) (by ring) (by ring) (hV β 0 0 (t - s) (x - y) (by linarith))
  have k1 : HasChaosSeriesSum P I β (fun k q => rhoK k (s + -s) (y + -y) (t' + -s) (x' + -y) q /
      heat ((t' + -s) - (s + -s)) ((x' + -y) - (y + -y))) (V β 0 0 (t' - s) (x' - y)) :=
    hcs_of_eq (by ring) (by ring) (by ring) (by ring) (hV β 0 0 (t' - s) (x' - y) (by linarith))
  have hid := (normalized_chaos_shift_joint_identDistrib P W I 2 (fun _ => s) (fun _ => y)
    ![t, t'] ![x, x'] (fun _ => β) (-s) (-y) ![V β s y t x, V β s y t' x']
    ![V β 0 0 (t - s) (x - y), V β 0 0 (t' - s) (x' - y)] hW (fun k _ => hI k)
    (Fin.forall_fin_two.mpr ⟨ht, ht'⟩)
    (Fin.forall_fin_two.mpr ⟨hV β s y t x ht.le, hV β s y t' x' ht'.le⟩)
    (Fin.forall_fin_two.mpr ⟨k0, k1⟩)).1
  have hu : Measurable fun v : Fin 2 → ℝ => ENNReal.ofReal |v 0 - v 1| ^ p :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))).pow_const p
  have h := (hid.comp hu).lintegral_eq
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_add_left_eq_sub] at h
  exact h.symm

/-- Two points with a common end: the time-reflection law (law_L5). (`prop:nogapbd`, amended L15). -/
lemma refl_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (p β s y s' y' t x : ℝ) (hs : s < t) (hs' : s' < t) :
    ∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s' y' t x ω| ^ p ∂P =
      ∫⁻ ω, ENNReal.ofReal |V β (-t) x (-s) y ω - V β (-t) x (-s') y' ω| ^ p ∂P := by
  have hid := (normalized_chaos_timeReflection_joint_identDistrib P W I 2 ![s, s'] ![y, y']
    (fun _ => t) (fun _ => x) (fun _ => β) ![V β s y t x, V β s' y' t x]
    ![V β (-t) x (-s) y, V β (-t) x (-s') y'] hW (fun k _ => hI k)
    (Fin.forall_fin_two.mpr ⟨hs, hs'⟩)
    (Fin.forall_fin_two.mpr ⟨hV β s y t x hs.le, hV β s' y' t x hs'.le⟩)
    (Fin.forall_fin_two.mpr ⟨hV β (-t) x (-s) y (by linarith),
      hV β (-t) x (-s') y' (by linarith)⟩)).1
  have hu : Measurable fun v : Fin 2 → ℝ => ENNReal.ofReal |v 0 - v 1| ^ p :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))).pow_const p
  have h := (hid.comp hu).lintegral_eq
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_add_left_eq_sub] at h
  exact h.symm

/-! ### Moves at a fixed temperature -/

/-- Comparison of one endpoint with its diagonal value: a time increment of the root sum from
duration `0` to `t - s ≤ T`. (`prop:nogapbd`, amended L15). -/
lemma one_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (htime : TimeHyp P V p c)
    (β T K s y t x : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hst : s ≤ t) (htT : t - s ≤ T) :
    (∫⁻ ω, ENNReal.ofReal |V β s y t x ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p * (t - s) ^ (p / 14)) *
        env P V p β T) ∧
    (∫⁻ ω, ENNReal.ofReal |V β s y t x ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p) * env P V p β T) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rw [lintegral_diag_zero hV hp0]
    exact ⟨zero_le, zero_le⟩
  rw [one_law hW hI hV p β s y t x hlt,
    ← lintegral_diag_right hV p β 0 0 0 (fun ω => V β 0 0 (t - s) 0 ω)]
  obtain ⟨h1, h2, -⟩ := root_time hp hc htime β T K 0 (t - s) 0 hT hK le_rfl (by linarith) htT
    (by rw [abs_zero]; linarith)
  rw [sub_zero] at h1
  exact ⟨h1, h2⟩

/-- A move of the end point at a common start `(s, y)`. (`prop:nogapbd`, amended L15). -/
lemma end_move {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K s y t x t' x' : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (ht : s ≤ t) (ht' : s ≤ t')
    (htT : t - s ≤ T) (ht'T : t' - s ≤ T) (hz : |x - y| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s y t' x' ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * T ^ p * K ^ p *
        |t - t'| ^ (p / 14) + d * |β| ^ p * |x - x'| ^ (p / 2))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ / 2 ≤ t - s → δ / 2 ≤ t' - s →
      ∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s y t' x' ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * (δ / 2) ^ (-3 * p / 2) *
          T ^ p * K ^ p * |t - t'| ^ (p / 4) + d * |β| ^ p * |x - x'| ^ (p / 2))) *
            env P V p β T) := by
  have hp1 : 1 ≤ p := by linarith
  have e1 : (t - s) - (t' - s) = t - t' := by ring
  have e2 : (x - y) - (x' - y) = x - x' := by ring
  refine ⟨?_, fun δ hδ h1 h2 => ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hst
    · rw [lintegral_diag_left hV p β s y x]
      refine (one_bound hW hI hV hp hc htime β T K s y t' x' hT hK ht' ht'T).1.trans
        (ofReal_mul_le _ ?_)
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t' - s)]
      refine diag_real hp1 hc.le hd.le ?_ ?_ ?_ ?_ ?_ <;> positivity
    rcases eq_or_lt_of_le ht' with rfl | hst'
    · rw [lintegral_diag_right hV p β s y x']
      refine (one_bound hW hI hV hp hc htime β T K s y t x hT hK ht htT).1.trans
        (ofReal_mul_le _ ?_)
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
      refine diag_real hp1 hc.le hd.le ?_ ?_ ?_ ?_ ?_ <;> positivity
    rw [end_law hW hI hV p β s y t x t' x' hst hst']
    have key := (root_incr hp hc hd htime hspace β T K (t - s) (t' - s) (x - y) (x' - y) hT hK
      (by linarith) htT (by linarith) ht'T hz).1
    rwa [e1, e2] at key
  · have hst : s < t := by linarith [hδ.1]
    have hst' : s < t' := by linarith [hδ.1]
    rw [end_law hW hI hV p β s y t x t' x' hst hst']
    have key := (root_incr hp hc hd htime hspace β T K (t - s) (t' - s) (x - y) (x' - y) hT hK
      (by linarith) htT (by linarith) ht'T hz).2 δ hδ h1 h2
    rwa [e1, e2] at key

/-- A move of the start point at a common end `(t, x)`: time reflection, then `end_move`. (`prop:nogapbd`, amended L15). -/
lemma start_move {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K s y s' y' t x : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hs : s ≤ t) (hs' : s' ≤ t)
    (hsT : t - s ≤ T) (hs'T : t - s' ≤ T) (hz : |y - x| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s' y' t x ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * T ^ p * K ^ p *
        |s - s'| ^ (p / 14) + d * |β| ^ p * |y - y'| ^ (p / 2))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ / 2 ≤ t - s → δ / 2 ≤ t - s' →
      ∫⁻ ω, ENNReal.ofReal |V β s y t x ω - V β s' y' t x ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ (p - 1) * (2 ^ p * c * |β| ^ p * (δ / 2) ^ (-3 * p / 2) *
          T ^ p * K ^ p * |s - s'| ^ (p / 4) + d * |β| ^ p * |y - y'| ^ (p / 2))) *
            env P V p β T) := by
  have hp1 : 1 ≤ p := by linarith
  have e : |(-s) - (-s')| = |s - s'| := by rw [neg_sub_neg, abs_sub_comm]
  refine ⟨?_, fun δ hδ h1 h2 => ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hst
    · rw [lintegral_diag_left hV p β s y x]
      refine (one_bound hW hI hV hp hc htime β T K s' y' s x hT hK hs' hs'T).1.trans
        (ofReal_mul_le _ ?_)
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - s')]
      refine diag_real hp1 hc.le hd.le ?_ ?_ ?_ ?_ ?_ <;> positivity
    rcases eq_or_lt_of_le hs' with rfl | hst'
    · rw [lintegral_diag_right hV p β s' y' x]
      refine (one_bound hW hI hV hp hc htime β T K s y s' x hT hK hs hsT).1.trans
        (ofReal_mul_le _ ?_)
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s' - s)]
      refine diag_real hp1 hc.le hd.le ?_ ?_ ?_ ?_ ?_ <;> positivity
    rw [refl_law hW hI hV p β s y s' y' t x hst hst']
    have key := (end_move hW hI hV hp hc hd htime hspace β T K (-t) x (-s) y (-s') y' hT hK
      (by linarith) (by linarith) (by linarith) (by linarith) hz).1
    rwa [e] at key
  · have hst : s < t := by linarith [hδ.1]
    have hst' : s' < t := by linarith [hδ.1]
    rw [refl_law hW hI hV p β s y s' y' t x hst hst']
    have key := (end_move hW hI hV hp hc hd htime hspace β T K (-t) x (-s) y (-s') y' hT hK
      (by linarith) (by linarith) (by linarith) (by linarith) hz).2 δ hδ (by linarith)
      (by linarith)
    rwa [e] at key


/-- The final assembly of the temperature and position terms. (`prop:nogapbd`, amended L15). -/
lemma temperature_position_coefficients_le {p c₆ M Kp Bp T2 A T4 Δβ E₁ E₂ : ℝ} (hc₆ : 0 ≤ c₆) (hM : 0 ≤ M)
    (hKp : 1 ≤ Kp) (hBp : 0 ≤ Bp) (hT2 : 0 ≤ T2) (hA : 0 ≤ A) (hT4 : 0 ≤ T4) (hΔβ : 0 ≤ Δβ)
    (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂) :
    2 ^ (p - 1) * (c₆ * T4 * Δβ * E₁ + M * Bp * T2 * Kp * A) ≤
      2 ^ p * (c₆ + M) * Kp * (Bp * T2 * A + T4 * E₂ * Δβ) := by
  have hq : (2 : ℝ) ^ (p - 1) ≤ 2 ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE₂ : 0 ≤ E₂ := hE₁.trans hE
  have h0 : 0 ≤ c₆ * T4 * Δβ * E₁ + M * Bp * T2 * Kp * A := by positivity
  have hin : c₆ * T4 * Δβ * E₁ + M * Bp * T2 * Kp * A ≤
      c₆ * T4 * Δβ * E₂ + M * Bp * T2 * Kp * A := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ c₆ * T4 * Δβ)
    linarith
  have h1 := mul_le_mul hq hin h0 (by positivity)
  have h2 : c₆ * T4 * E₂ * Δβ ≤ Kp * (c₆ * T4 * E₂ * Δβ) :=
    le_mul_of_one_le_left (by positivity) hKp
  have h3 : 0 ≤ 2 ^ p * c₆ * Kp * Bp * T2 * A := by positivity
  have h4 : 0 ≤ 2 ^ p * M * Kp * T4 * E₂ * Δβ := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ p)
  linarith


/-- Enlarging the coordinate estimate only at the final `prop:nogapbd` interface. -/
lemma position_enlarge {M b G₁ G₂ S U Y X : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hGG : G₁ ≤ G₂) (hG : 1 ≤ G₂) (hS : 0 ≤ S) (hU : 0 ≤ U) (hY : 0 ≤ Y) (hX : 0 ≤ X) :
    M * b * (G₁ * (S + U) + Y + X) ≤ M * b * G₂ * (Y + X + U + S) := by
  calc M * b * (G₁ * (S + U) + Y + X)
      ≤ M * b * (G₂ * (S + U) + G₂ * Y + G₂ * X) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hGG (add_nonneg hS hU))
            (le_mul_of_one_le_left hY hG)) (le_mul_of_one_le_left hX hG)) (mul_nonneg hM hb)
    _ = _ := by ring

end GreensCDRP.CoordinateBounds
