module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Moment.EndpointFourth
import GreensCDRP.Chaos.Moment.PositiveEnvelope
import GreensCDRP.WalshChaos.PointwiseChaosSum
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Tactic

/-!
# Run 087 intake: mom_MF

Normalized chaos increments satisfy uniform moment bounds on compact parameter sets.

Origin: Run 086 (drafting), audited in Run 087 (group IMa)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- A real power of `L ≥ 1` is at most a factorial times `exp L`. -/
private lemma rpow_le_factorial_mul_exp (L a : ℝ) (hL : 1 ≤ L) :
    L ^ a ≤ ((Nat.ceil a).factorial : ℝ) * Real.exp L := by
  have h1 : L ^ a ≤ L ^ ((Nat.ceil a : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil a)
  rw [Real.rpow_natCast] at h1
  have h2 := Real.pow_div_factorial_le_exp L (by linarith) (Nat.ceil a)
  have hf : (0 : ℝ) < ((Nat.ceil a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h2
  linarith

theorem normalized_chaos_compact_increment_moment_le :
    ∀ p : ℝ, 70 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ (T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ)
          (V₁ V₂ : Lp ℝ 2 P),
          1 ≤ T → 1 ≤ K → 1 ≤ B →
          s₁ ≤ t₁ → s₂ ≤ t₂ →
          |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
          |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
          |β₁| ≤ B → |β₂| ≤ B →
          HasChaosSeriesSum P I β₁
            (fun k q => rhoK k s₁ y₁ t₁ x₁ q / heat (t₁ - s₁) (x₁ - y₁)) V₁ →
          HasChaosSeriesSum P I β₂
            (fun k q => rhoK k s₂ y₂ t₂ x₂ q / heat (t₂ - s₂) (x₂ - y₂)) V₂ →
          (∫⁻ ω, ENNReal.ofReal |V₁ ω - V₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * B ^ 4 * T) * K ^ p *
              (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
                |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p)) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA, hBN⟩ := normalized_chaos_increment_fourth_le.{u} p (by linarith)
  obtain ⟨M, hM, hMB⟩ := normalized_chaos_positive_envelope.{u} p hp0
  set c₁ : ℝ := ((Nat.ceil (3 * p)).factorial : ℝ) with hc₁
  set c₂ : ℝ := ((Nat.ceil (p / 4)).factorial : ℝ) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set Q : ℝ := (2 : ℝ) ^ (2 * p) * c₁ + (2 : ℝ) ^ (p / 4) * c₂ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C₀ : ℝ := A * (2 : ℝ) ^ p * M * Q with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀ + 1 + 2 * A + 2 * M, by positivity, ?_⟩
  intro Ω m P W hW I hI T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ V₁ V₂ hT hK hB hst₁ hst₂
    hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂ hβ₁ hβ₂ hV₁ hV₂
  classical
  -- A complete normalized family through the two supplied sums.
  have hex : ∀ b s y t x : ℝ, s ≤ t → ∃ V : Lp ℝ 2 P, HasChaosSeriesSum P I b
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V := by
    intro b s y t x hst
    rcases lt_or_eq_of_le hst with h | h
    · obtain ⟨V, -, hV, -⟩ :=
        exists_pointwise_normalized_chaos_noise_version P W hW I hI s y t x b h
      exact ⟨V, hV⟩
    · subst h
      exact ⟨0, hasChaosSeriesSum_normalized_diagonal P I s y x b⟩
  let V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P := fun b s y t x =>
    if h : s ≤ t then Classical.choose (hex b s y t x h) else 0
  have hV : ∀ b s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I b
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V b s y t x) := by
    intro b s y t x h
    simp only [V, h, ↓reduceDIte]
    exact Classical.choose_spec (hex b s y t x h)
  have e₁ : V β₁ s₁ y₁ t₁ x₁ = V₁ :=
    hasChaosSeriesSum_unique P I β₁ _ _ _ (hV _ _ _ _ _ hst₁) hV₁
  have e₂ : V β₂ s₂ y₂ t₂ x₂ = V₂ :=
    hasChaosSeriesSum_unique P I β₂ _ _ _ (hV _ _ _ _ _ hst₂) hV₂
  -- The unabsorbed endpoint estimate at the pair horizon.
  have hb := hBN Ω P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ hst₁ hst₂
  have hB0 : 0 < B := by linarith
  have hb1 := (hb B hB0 β₁ (abs_le.mp hβ₁) β₂ (abs_le.mp hβ₂)).1
  dsimp only at hb1
  rw [e₁, e₂] at hb1
  simp only [add_sub_add_left_eq_sub] at hb1
  set T' : ℝ := max 1 (max |t₁ - t₂| (max (t₁ - s₁) (t₂ - s₂))) with hT'
  set K' : ℝ := max 1 (max |x₁ - x₂| (max |y₁ - y₂|
    (max |x₁ - y₁| (max |x₁ - y₂| (max |x₂ - y₁| |x₂ - y₂|))))) with hK'
  -- The envelope at the pair horizon, from the positive envelope.
  have hT'1 : 1 ≤ T' := le_max_left _ _
  have hD := hMB Ω P W hW I hI (fun b r => V b 0 0 r 0)
    (fun b r hr => by simpa only [sub_zero] using hV b 0 0 r 0 hr) T' B (by linarith)
  dsimp only at hD
  -- Elementary box bounds.
  obtain ⟨hs₁l, hs₁u⟩ := abs_le.mp hs₁
  obtain ⟨ht₁l, ht₁u⟩ := abs_le.mp ht₁
  obtain ⟨hs₂l, hs₂u⟩ := abs_le.mp hs₂
  obtain ⟨ht₂l, ht₂u⟩ := abs_le.mp ht₂
  obtain ⟨hy₁l, hy₁u⟩ := abs_le.mp hy₁
  obtain ⟨hx₁l, hx₁u⟩ := abs_le.mp hx₁
  obtain ⟨hy₂l, hy₂u⟩ := abs_le.mp hy₂
  obtain ⟨hx₂l, hx₂u⟩ := abs_le.mp hx₂
  have h2K : ∀ a b : ℝ, -K ≤ a → a ≤ K → -K ≤ b → b ≤ K → |a - b| ≤ 2 * K :=
    fun a b h1 h2 h3 h4 => abs_le.mpr ⟨by linarith, by linarith⟩
  have hT'2 : T' ≤ 2 * T :=
    max_le (by linarith) (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
      (max_le (by linarith) (by linarith)))
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK'2 : K' ≤ 2 * K :=
    max_le (by linarith) (max_le (h2K _ _ hx₁l hx₁u hx₂l hx₂u)
      (max_le (h2K _ _ hy₁l hy₁u hy₂l hy₂u)
        (max_le (h2K _ _ hx₁l hx₁u hy₁l hy₁u)
          (max_le (h2K _ _ hx₁l hx₁u hy₂l hy₂u)
            (max_le (h2K _ _ hx₂l hx₂u hy₁l hy₁u) (h2K _ _ hx₂l hx₂u hy₂l hy₂u))))))
  -- The scaling variable.
  set L : ℝ := B ^ 4 * T with hL
  have hB4 : B ≤ B ^ 4 := le_self_pow₀ hB (by norm_num)
  have hB41 : 1 ≤ B ^ 4 := one_le_pow₀ hB
  have hBL : B ≤ L := by
    have : B ^ 4 ≤ B ^ 4 * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  have hTL : T ≤ L := le_mul_of_one_le_left (by linarith) hB41
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- Polynomial factors.
  have hP1 : B ^ p * T' ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * c₁ * Real.exp L := by
    have h1 : B ^ p ≤ L ^ p := Real.rpow_le_rpow (by linarith) hBL hp0.le
    have h2 : T' ^ (2 * p) ≤ (2 * L) ^ (2 * p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h3 : (2 * L) ^ (2 * p) = (2 : ℝ) ^ (2 * p) * L ^ (2 * p) :=
      Real.mul_rpow (by norm_num) hL0.le
    have h4 : L ^ p * L ^ (2 * p) = L ^ (3 * p) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    have h5 := rpow_le_factorial_mul_exp L (3 * p) hL1
    calc B ^ p * T' ^ (2 * p) ≤ L ^ p * ((2 : ℝ) ^ (2 * p) * L ^ (2 * p)) := by
          rw [← h3]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * p) * L ^ (3 * p) := by rw [← h4]; ring
      _ ≤ (2 : ℝ) ^ (2 * p) * (c₁ * Real.exp L) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (2 : ℝ) ^ (2 * p) * c₁ * Real.exp L := by ring
  have hP2 : T' ^ (p / 4) ≤ (2 : ℝ) ^ (p / 4) * c₂ * Real.exp L := by
    have h2 : T' ^ (p / 4) ≤ (2 * L) ^ (p / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h3 : (2 * L) ^ (p / 4) = (2 : ℝ) ^ (p / 4) * L ^ (p / 4) :=
      Real.mul_rpow (by norm_num) hL0.le
    have h5 := rpow_le_factorial_mul_exp L (p / 4) hL1
    calc T' ^ (p / 4) ≤ (2 : ℝ) ^ (p / 4) * L ^ (p / 4) := h3 ▸ h2
      _ ≤ (2 : ℝ) ^ (p / 4) * (c₂ * Real.exp L) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (2 : ℝ) ^ (p / 4) * c₂ * Real.exp L := by ring
  have hEA : Real.exp (A * B ^ 4 * T') ≤ Real.exp (2 * A * L) := by
    apply Real.exp_le_exp.mpr
    calc A * B ^ 4 * T' ≤ A * B ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left hT'2 (by positivity)
      _ = 2 * A * L := by rw [hL]; ring
  have hEM : Real.exp (M * B ^ 4 * T') ≤ Real.exp (2 * M * L) := by
    apply Real.exp_le_exp.mpr
    calc M * B ^ 4 * T' ≤ M * B ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left hT'2 (by positivity)
      _ = 2 * M * L := by rw [hL]; ring
  have hKp : K' ^ p ≤ (2 : ℝ) ^ p * K ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hK'2 hp0.le
  -- The increment sums.
  set S₁ : ℝ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
    |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14) with hS₁
  set Δ : ℝ := |β₁ - β₂| ^ p with hΔ
  set S : ℝ := |s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
    |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p with hS
  have hΔ0 : 0 ≤ Δ := by positivity
  have hS₁0 : 0 ≤ S₁ := by positivity
  have hS₁S : S₁ ≤ S := by simp only [hS₁, hS]; linarith
  have hΔS : Δ ≤ S := by
    simp only [hΔ, hS]
    have : 0 ≤ |s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
      |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) := by positivity
    linarith
  have hinner : B ^ p * T' ^ (2 * p) * S₁ + T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') * Δ ≤
      Q * Real.exp ((1 + 2 * A) * L) * S := by
    have hX2 : T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') ≤
        (2 : ℝ) ^ (p / 4) * c₂ * Real.exp ((1 + 2 * A) * L) := by
      calc T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') ≤
          ((2 : ℝ) ^ (p / 4) * c₂ * Real.exp L) * Real.exp (2 * A * L) :=
            mul_le_mul hP2 hEA (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (p / 4) * c₂ * Real.exp ((1 + 2 * A) * L) := by
            rw [mul_assoc _ (Real.exp L), ← Real.exp_add]
            ring_nf
    have hX1 : B ^ p * T' ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * c₁ * Real.exp ((1 + 2 * A) * L) := by
      refine hP1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [add_mul, one_mul]
      have h2AL : 0 ≤ 2 * A * L := by positivity
      linarith
    calc B ^ p * T' ^ (2 * p) * S₁ + T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') * Δ ≤
        ((2 : ℝ) ^ (2 * p) * c₁ * Real.exp ((1 + 2 * A) * L)) * S +
          ((2 : ℝ) ^ (p / 4) * c₂ * Real.exp ((1 + 2 * A) * L)) * S :=
          add_le_add (mul_le_mul hX1 hS₁S hS₁0 (by positivity))
            (mul_le_mul hX2 hΔS hΔ0 (by positivity))
      _ = Q * Real.exp ((1 + 2 * A) * L) * S := by simp only [hQ]; ring
  have hfin : A * K' ^ p *
      (B ^ p * T' ^ (2 * p) * S₁ + T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') * Δ) *
        (M * Real.exp (M * B ^ 4 * T')) ≤
      (C₀ + 1 + 2 * A + 2 * M) * Real.exp ((C₀ + 1 + 2 * A + 2 * M) * B ^ 4 * T) *
        K ^ p * S := by
    have hinner0 : 0 ≤ B ^ p * T' ^ (2 * p) * S₁ +
        T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') * Δ := by positivity
    calc A * K' ^ p *
          (B ^ p * T' ^ (2 * p) * S₁ + T' ^ (p / 4) * Real.exp (A * B ^ 4 * T') * Δ) *
            (M * Real.exp (M * B ^ 4 * T')) ≤
        A * ((2 : ℝ) ^ p * K ^ p) * (Q * Real.exp ((1 + 2 * A) * L) * S) *
          (M * Real.exp (2 * M * L)) := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_left hEM hM.le) (by positivity)
            (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKp hA.le) hinner hinner0
            (by positivity)
      _ = C₀ * (Real.exp ((1 + 2 * A) * L) * Real.exp (2 * M * L)) * K ^ p * S := by
          simp only [hC₀]; ring
      _ = C₀ * Real.exp ((1 + 2 * A + 2 * M) * L) * K ^ p * S := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ (C₀ + 1 + 2 * A + 2 * M) * Real.exp ((C₀ + 1 + 2 * A + 2 * M) * B ^ 4 * T) *
            K ^ p * S := by
          have hK0 : 0 ≤ K ^ p := by positivity
          have hS0 : 0 ≤ S := by positivity
          have harg : (1 + 2 * A + 2 * M) * L ≤ (C₀ + 1 + 2 * A + 2 * M) * B ^ 4 * T := by
            rw [show (C₀ + 1 + 2 * A + 2 * M) * B ^ 4 * T =
              (C₀ + 1 + 2 * A + 2 * M) * L by simp only [hL]; ring]
            exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
          have hE := Real.exp_le_exp.mpr harg
          have hC : C₀ ≤ C₀ + 1 + 2 * A + 2 * M := by linarith
          apply mul_le_mul_of_nonneg_right _ hS0
          apply mul_le_mul_of_nonneg_right _ hK0
          exact mul_le_mul hC hE (by positivity) (by positivity)
  -- Assemble.
  refine hb1.trans ((mul_le_mul' le_rfl hD.2.2).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

end GreensCDRP

end
