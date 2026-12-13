module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Moment.EndpointFourth

/-!
# Run 087 intake: mom_BNplus

Normalized chaos increments satisfy positive-moment bounds with exponential envelopes.

Origin: Run 086 (drafting), audited in Run 087 (group IMb)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- For `B, T ≥ 1` and `p ≥ 4`: `B^p T^{2p} ≤ 8! e^{B^p T^{p/4}}`. -/
private lemma absorb_polynomial {p B T : ℝ} (hp : 4 ≤ p) (hB : 1 ≤ B) (hT : 1 ≤ T) :
    B ^ p * T ^ (2 * p) ≤ (Nat.factorial 8 : ℝ) * Real.exp (B ^ p * T ^ (p / 4)) := by
  have hBp : 1 ≤ B ^ p := Real.one_le_rpow hB (by linarith)
  have hTp : 1 ≤ T ^ (p / 4) := Real.one_le_rpow hT (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hTeq : T ^ (2 * p) = (T ^ (p / 4)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
    congr 1
    push_cast
    ring
  have hu : B ^ p * T ^ (2 * p) ≤ (B ^ p * T ^ (p / 4)) ^ 8 := by
    rw [mul_pow, hTeq]
    have h8 : B ^ p ≤ (B ^ p) ^ 8 := le_self_pow₀ hBp (by norm_num)
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hf : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
  have he := Real.pow_div_factorial_le_exp (B ^ p * T ^ (p / 4)) (by positivity) 8
  rw [div_le_iff₀ hf] at he
  linarith

/-- For `B, T ≥ 1`, `p ≥ 4` and `A ≥ 0`: `T^{p/4} e^{A B⁴ T} ≤ e^{(1+A) B^p T^{p/4}}`. -/
private lemma absorb_temperature {p B T A : ℝ} (hp : 4 ≤ p) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hA : 0 ≤ A) :
    T ^ (p / 4) * Real.exp (A * B ^ 4 * T) ≤
      Real.exp ((1 + A) * (B ^ p * T ^ (p / 4))) := by
  have hBp : 1 ≤ B ^ p := Real.one_le_rpow hB (by linarith)
  have hTp : 1 ≤ T ^ (p / 4) := Real.one_le_rpow hT (by linarith)
  have hB4 : B ^ 4 ≤ B ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)
  have hTT : T ≤ T ^ (p / 4) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (p / 4) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hprod : B ^ 4 * T ≤ B ^ p * T ^ (p / 4) :=
    mul_le_mul hB4 hTT (by linarith) (by linarith)
  have h1 : T ^ (p / 4) ≤ Real.exp (B ^ p * T ^ (p / 4)) := by
    have := Real.add_one_le_exp (B ^ p * T ^ (p / 4))
    nlinarith
  have h2 : Real.exp (A * B ^ 4 * T) ≤ Real.exp (A * (B ^ p * T ^ (p / 4))) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hA
  calc T ^ (p / 4) * Real.exp (A * B ^ 4 * T)
      ≤ Real.exp (B ^ p * T ^ (p / 4)) * Real.exp (A * (B ^ p * T ^ (p / 4))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((1 + A) * (B ^ p * T ^ (p / 4))) := by
        rw [← Real.exp_add]
        ring_nf

/-- The absorption behind the second and third displays: with `C = A (8! + 1) + A + 1`,
`A K^p (B^p T^{2p} a + T^{p/4} e^{A B⁴ T} d) ≤ C e^{C B^p T^{p/4}} K^p (a + d)` whenever
`a ≤ g a'` and `d ≤ g d` for a factor `g ≥ 1`; here `g = δ^{-3p/2}` or `g = 1`. -/
private lemma absorb_display {p A B T Kp a a' d g : ℝ} (hp : 4 ≤ p) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hT : 1 ≤ T) (hKp : 0 ≤ Kp) (ha' : 0 ≤ a') (hd : 0 ≤ d) (hg : 1 ≤ g) (ha : a = g * a') :
    A * Kp * (B ^ p * T ^ (2 * p) * a + T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d) ≤
      (A * ((Nat.factorial 8 : ℝ) + 1) + A + 1) *
        Real.exp ((A * ((Nat.factorial 8 : ℝ) + 1) + A + 1) * B ^ p * T ^ (p / 4)) *
          g * Kp * (a' + d) := by
  set c₈ : ℝ := (Nat.factorial 8 : ℝ) with hc₈
  set C : ℝ := A * (c₈ + 1) + A + 1 with hC
  set u : ℝ := B ^ p * T ^ (p / 4) with hu
  have hc₈0 : 0 ≤ c₈ := by positivity
  have hBp : 1 ≤ B ^ p := Real.one_le_rpow hB (by linarith)
  have hu0 : 0 ≤ u := by positivity
  have hAc8 : 0 ≤ A * (c₈ + 1) := by positivity
  have hP1 : B ^ p * T ^ (2 * p) ≤ c₈ * Real.exp u := absorb_polynomial hp hB hT
  have hP2 : T ^ (p / 4) * Real.exp (A * B ^ 4 * T) ≤ Real.exp ((1 + A) * u) :=
    absorb_temperature hp hB hT hA
  have hEu : Real.exp u ≤ Real.exp (C * u) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left hu0 (by linarith))
  have hEC : Real.exp ((1 + A) * u) ≤ Real.exp (C * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hu0)
  have hCu : C * B ^ p * T ^ (p / 4) = C * u := by rw [hu]; ring
  rw [hCu]
  set E : ℝ := Real.exp (C * u) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hg0 : 0 ≤ g := by linarith
  have e1 : B ^ p * T ^ (2 * p) * a ≤ c₈ * E * (g * a') := by
    rw [ha]
    exact mul_le_mul_of_nonneg_right (hP1.trans (mul_le_mul_of_nonneg_left hEu hc₈0))
      (mul_nonneg hg0 ha')
  have e2 : T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d ≤ E * (g * d) :=
    calc T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d ≤ E * d :=
          mul_le_mul_of_nonneg_right (hP2.trans hEC) hd
      _ ≤ E * (g * d) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd hg) hE0
  have hin : B ^ p * T ^ (2 * p) * a + T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d ≤
      (c₈ + 1) * E * g * (a' + d) := by
    have hx : 0 ≤ E * (g * a') + c₈ * (E * (g * d)) := by positivity
    have hid : (c₈ + 1) * E * g * (a' + d) =
        c₈ * E * (g * a') + E * (g * d) + (E * (g * a') + c₈ * (E * (g * d))) := by ring
    calc B ^ p * T ^ (2 * p) * a + T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d
        ≤ c₈ * E * (g * a') + E * (g * d) := add_le_add e1 e2
      _ ≤ c₈ * E * (g * a') + E * (g * d) + (E * (g * a') + c₈ * (E * (g * d))) :=
          le_add_of_nonneg_right hx
      _ = (c₈ + 1) * E * g * (a' + d) := hid.symm
  have hAc : A * (c₈ + 1) ≤ C := by linarith
  calc A * Kp * (B ^ p * T ^ (2 * p) * a + T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * d)
      ≤ A * Kp * ((c₈ + 1) * E * g * (a' + d)) :=
        mul_le_mul_of_nonneg_left hin (mul_nonneg hA hKp)
    _ = (A * (c₈ + 1)) * (E * g * Kp * (a' + d)) := by ring
    _ ≤ C * (E * g * Kp * (a' + d)) := mul_le_mul_of_nonneg_right hAc (by positivity)
    _ = C * E * g * Kp * (a' + d) := by ring

theorem normalized_chaos_positive_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
        (∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
          (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x)) →
        ∀ s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ, s₁ ≤ t₁ → s₂ ≤ t₂ →
        let T := max 1 (max |t₁ - t₂| (max (t₁ - s₁) (t₂ - s₂)))
        let K := max 1 (max |x₁ - x₂| (max |y₁ - y₂|
          (max |x₁ - y₁| (max |x₁ - y₂| (max |x₂ - y₁| |x₂ - y₂|)))))
        let X : ℝ → ℝ → ℝ → ℝ → ℝ → Ω → ℝ := fun b s y t x ω =>
          1 + V b s y t x ω
        let w : ℝ → ℝ → ℝ≥0∞ := fun q z =>
          if q = 0 then 1 else if q < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ q
        let D : ℝ → ℝ → ℝ≥0∞ := fun q b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T), ∫⁻ ω, w q (X b 0 0 r 0 ω) ∂P
        let A₁₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
          |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14)
        let A₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
          |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4)
        (∀ B : ℝ, 0 < B → ∀ β ∈ Set.Icc (-B) B,
          (∫⁻ ω, ENNReal.ofReal |X β s₁ y₁ t₁ x₁ ω - X β s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * B ^ p * T ^ (2 * p) * K ^ p * A₁₄) * D p B) ∧
        (∀ B : ℝ, 1 ≤ B → ∀ β₁ ∈ Set.Icc (-B) B, ∀ β₂ ∈ Set.Icc (-B) B,
          ((∫⁻ ω, ENNReal.ofReal
              |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ p *
              (A₁₄ + |β₁ - β₂| ^ p)) * D p B) ∧
          (∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ < t₁ - s₁ → δ < t₂ - s₂ →
            (∫⁻ ω, ENNReal.ofReal
                |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
              ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) *
                δ ^ (-3 * p / 2) * K ^ p * (A₄ + |β₁ - β₂| ^ p)) * D p B)) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have hp4 : 4 ≤ p := by linarith
  obtain ⟨A, hA, hS⟩ := normalized_chaos_increment_fourth_le.{u} p hp
  refine ⟨A * ((Nat.factorial 8 : ℝ) + 1) + A + 1, by positivity, ?_⟩
  intro Ω _ P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ hst₁ hst₂ T K X w D A₁₄ A₄
  have hS' := hS Ω P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ hst₁ hst₂
  have hT1 : 1 ≤ T := le_max_left _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hA14 : 0 ≤ A₁₄ := by simp only [A₁₄]; positivity
  have hA4 : 0 ≤ A₄ := by simp only [A₄]; positivity
  have hKp : 0 ≤ K ^ p := by positivity
  have hT0 : 0 ≤ T := by linarith
  refine ⟨?_, ?_⟩
  · -- Fixed temperature: the temperature term vanishes.
    intro B hB β hβ
    have h1 : (∫⁻ ω, ENNReal.ofReal |X β s₁ y₁ t₁ x₁ ω - X β s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
        ENNReal.ofReal (A * K ^ p * (B ^ p * T ^ (2 * p) * A₁₄ +
          T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * |β - β| ^ p)) * D p B :=
      (hS' B hB β hβ β hβ).1
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, add_zero]
    have h0 : 0 ≤ B ^ p * T ^ (2 * p) * K ^ p * A₁₄ := by positivity
    have hAC : A ≤ A * ((Nat.factorial 8 : ℝ) + 1) + A + 1 := by
      have : 0 ≤ A * ((Nat.factorial 8 : ℝ) + 1) := by positivity
      linarith
    calc A * K ^ p * (B ^ p * T ^ (2 * p) * A₁₄)
        = A * (B ^ p * T ^ (2 * p) * K ^ p * A₁₄) := by ring
      _ ≤ (A * ((Nat.factorial 8 : ℝ) + 1) + A + 1) * (B ^ p * T ^ (2 * p) * K ^ p * A₁₄) :=
          mul_le_mul_of_nonneg_right hAC h0
      _ = _ := by ring
  · -- Varying temperature, `B ≥ 1`: absorb the polynomial factors.
    intro B hB β₁ hβ₁ β₂ hβ₂
    have hB0 : 0 < B := by linarith
    have hΔ : 0 ≤ |β₁ - β₂| ^ p := by positivity
    obtain ⟨h1, h2⟩ := hS' B hB0 β₁ hβ₁ β₂ hβ₂
    refine ⟨h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl),
      fun δ hδ hδ₁ hδ₂ => (h2 δ hδ hδ₁ hδ₂).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
    · have := absorb_display hp4 hA.le hB hT1 hKp hA14 hΔ le_rfl (one_mul A₁₄).symm
      rw [mul_one] at this
      exact this
    · have hδp : 1 ≤ δ ^ (-3 * p / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ.1 hδ.2.le (by linarith)
      have := absorb_display hp4 hA.le hB hT1 hKp hA4 hΔ hδp rfl
      calc _ = A * K ^ p * (B ^ p * T ^ (2 * p) * (δ ^ (-3 * p / 2) * A₄) +
              T ^ (p / 4) * Real.exp (A * B ^ 4 * T) * |β₁ - β₂| ^ p) := by ring
        _ ≤ _ := this

end GreensCDRP

end
