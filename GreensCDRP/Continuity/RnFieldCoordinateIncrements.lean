module
public import GreensCDRP.Continuity.CoordinateEndpointBounds

/-!
# Coordinatewise CDRP increment bounds (`prop:nogapbd`, `prop:rncont`)

The proof keeps space and temperature increments free of the radius factor.
Time increments use L15 (amended 2026-12-08), by comparison with 1 for long gaps.
-/
open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace GreensCDRP
open CoordinateBounds
universe u

/-! ### The four coordinatewise statements -/

/-- The joint CDRP coordinate increment estimate (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K → 1 ≤ B →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K → |β₁| ≤ B → |β₂| ≤ B →
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂)| ^ p ∂P) ≤
        ENNReal.ofReal (C * Real.exp (C * B ^ 4 * T) *
          (K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p)) := by
  intro p hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c, d, c₆, hc, hd, hc₆, hin⟩ := root_inputs.{u} p hp2
  obtain ⟨M, hM, hMB⟩ := normalized_chaos_positive_envelope.{u} p hp0
  set F : ℝ := ((Nat.ceil (3 * p)).factorial : ℝ) with hF
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  set κ : ℝ := (2 ^ p) ^ 5 * (c + d) with hκ
  set W₁ : ℝ := c₆ * 2 ^ (p / 4) * F with hW₁
  set W₂ : ℝ := κ * (2 ^ p * 2 ^ p) * F with hW₂
  refine ⟨2 ^ (p - 1) * (W₁ + W₂) * M + 1 + 2 * c₆ + 2 * M, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ hT hK hB hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ hβ₁ hβ₂
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  obtain ⟨I, hI, V, hV, hrep⟩ := field_family hZ
  obtain ⟨htime, hspace, htemperature', hmono⟩ := hin Ω P W hW I hI V hV
  obtain ⟨hd₁, hd₂, hk11, hk12, hk21, hk22⟩ :=
    box_bounds hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
  rw [pair_field hrep p s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂]
  have hT0 : 0 ≤ 2 * T := by linarith
  -- the temperature move at endpoint 1, then the positions at temperature `β₂`
  have htemp := temp_bound hW hI hV hp2 hc₆ htemperature' hmono β₁ β₂ B (2 * T) s₁ y₁ t₁ x₁ h₁ hd₁
    hβ₁ hβ₂
  have hpos := (pos_bound hW hI hV hp2 hc hd htime hspace β₂ (2 * T) (2 * K) s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    (by linarith) (by linarith) h₁ h₂ hd₁ hd₂ hk11 hk12 hk21 hk22).1
  have hbB : |β₂| ^ p ≤ B ^ p := Real.rpow_le_rpow (abs_nonneg _) hβ₂ hp0.le
  have hpos' : ∫⁻ ω, ENNReal.ofReal |V β₂ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
      ENNReal.ofReal (κ * B ^ p * ((2 * T) ^ p * (2 * K) ^ p *
        (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2))) * env P V p B (2 * T) := by
    refine hpos.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmono β₂ B (2 * T) hT0 hβ₂))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbB (by positivity))
      (by positivity)
  have htri := tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) htemp hpos'
  -- the positive envelope at horizon `2T`
  have hroot : ∀ b r : ℝ, 0 ≤ r → HasChaosSeriesSum P I b
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V b 0 0 r 0) := fun b r hr => by
    simpa only [sub_zero] using hV b 0 0 r 0 hr
  have hD := hMB Ω P W hW I hI (fun b r => V b 0 0 r 0) hroot (2 * T) B hT0
  dsimp only at hD
  simp only [hpne, hpnlt, false_and, ↓reduceIte] at hD
  have hEnv : env P V p B (2 * T) ≤ ENNReal.ofReal (M * Real.exp (M * B ^ 4 * (2 * T))) :=
    hD.2.2
  refine htri.trans ((mul_le_mul' le_rfl hEnv).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- real bookkeeping
  obtain ⟨hL1, hTL, hBTL, hBL⟩ := scale_bounds (T := T) (B := B) hp0 hT hB
  set L := B ^ 4 * T with hL
  have hLexp : L ^ (3 * p) ≤ F * Real.exp L := rpow_le_factorial_mul_exp L (3 * p) hL1
  have hexpL : Real.exp L ≤ Real.exp ((1 + 2 * c₆) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hS : 0 ≤ |s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) := by positivity
  have ha : c₆ * (2 * T) ^ (p / 4) * |β₁ - β₂| ^ p * Real.exp (c₆ * B ^ 4 * (2 * T)) ≤
      W₁ * Real.exp ((1 + 2 * c₆) * L) * |β₁ - β₂| ^ p := by
    have e1 : (2 * T) ^ (p / 4) = 2 ^ (p / 4) * T ^ (p / 4) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have e2 : Real.exp (c₆ * B ^ 4 * (2 * T)) = Real.exp (2 * c₆ * L) := by
      rw [hL]; ring_nf
    have e3 : Real.exp L * Real.exp (2 * c₆ * L) = Real.exp ((1 + 2 * c₆) * L) := by
      rw [← Real.exp_add]; ring_nf
    have hT4 : T ^ (p / 4) ≤ F * Real.exp L := hTL.trans hLexp
    rw [e1, e2, hW₁, ← e3]
    have := mul_le_mul_of_nonneg_left hT4 (by positivity : (0 : ℝ) ≤ c₆ * 2 ^ (p / 4))
    calc c₆ * (2 ^ (p / 4) * T ^ (p / 4)) * |β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)
        = (c₆ * 2 ^ (p / 4) * T ^ (p / 4)) * (|β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)) := by ring
      _ ≤ (c₆ * 2 ^ (p / 4) * (F * Real.exp L)) * (|β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hb : κ * B ^ p * ((2 * T) ^ p * (2 * K) ^ p *
        (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2)) ≤
      W₂ * Real.exp ((1 + 2 * c₆) * L) * (K ^ p * (|s₁ - s₂| ^ (p / 14) +
        |t₁ - t₂| ^ (p / 14)) + |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) := by
    rw [doubled_scale (by linarith) (by linarith)]
    have hG : (1 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow (by norm_num) hp0.le)
    have h1 := fixed_real (κ := κ) (b := B ^ p) (Q := T ^ p * K ^ p)
      (R := |s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) (Y := |y₁ - y₂| ^ (p / 2))
      (X := |x₁ - x₂| ^ (p / 2)) (by positivity) (by positivity) hG (by positivity)
      (by positivity)
    refine h1.trans ?_
    -- `B^p T^p K^p R + B^p (Y + X) ≤ F e^L (K^p R + Y + X)`
    have hB1 : B ^ p * (T ^ p * K ^ p) ≤ F * Real.exp L * K ^ p := by
      have := hBTL.trans hLexp
      calc B ^ p * (T ^ p * K ^ p) = (B ^ p * T ^ p) * K ^ p := by ring
        _ ≤ F * Real.exp L * K ^ p := mul_le_mul_of_nonneg_right this (by positivity)
    have hB2 : B ^ p ≤ F * Real.exp L := hBL.trans hLexp
    have hYX : 0 ≤ |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) := by positivity
    have k1 := mul_le_mul_of_nonneg_right hB1 hS
    have k2 := mul_le_mul_of_nonneg_right hB2 hYX
    have hFe : F * Real.exp L ≤ F * Real.exp ((1 + 2 * c₆) * L) :=
      mul_le_mul_of_nonneg_left hexpL (by linarith)
    have hQ0 : 0 ≤ K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
        |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) := by positivity
    have k3 := mul_le_mul_of_nonneg_right hFe hQ0
    have hκG : 0 ≤ κ * (2 ^ p * 2 ^ p) := by positivity
    calc κ * (2 ^ p * 2 ^ p) * B ^ p * (T ^ p * K ^ p *
          (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) + |y₁ - y₂| ^ (p / 2) +
            |x₁ - x₂| ^ (p / 2))
        = κ * (2 ^ p * 2 ^ p) * (B ^ p * (T ^ p * K ^ p) *
          (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
          B ^ p * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) := by ring
      _ ≤ κ * (2 ^ p * 2 ^ p) * (F * Real.exp L * K ^ p *
          (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
          F * Real.exp L * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add k1 k2) hκG
      _ = κ * (2 ^ p * 2 ^ p) * (F * Real.exp L) *
          (K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) := by ring
      _ ≤ κ * (2 ^ p * 2 ^ p) * (F * Real.exp ((1 + 2 * c₆) * L)) *
          (K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) := by
          rw [mul_assoc (κ * _), mul_assoc (κ * _)]
          exact mul_le_mul_of_nonneg_left k3 hκG
      _ = _ := by rw [hW₂]; ring
  have hfin := joint_real (p := p) (hW₁ := by positivity) (hW₂ := by positivity) (hM := hM.le)
    (hc₆ := hc₆.le) (hL := by linarith) (hQ := by positivity) (hΔ := by positivity)
    (hE0 := by positivity) ha hb
    (show M * Real.exp (M * B ^ 4 * (2 * T)) ≤ M * Real.exp (2 * M * L) by
      rw [hL]; apply le_of_eq; ring_nf)
  refine hfin.trans (le_of_eq ?_)
  rw [hL]
  ring_nf

/-- The joint CDRP coordinate increment estimate away from the time diagonal (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_gap_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K → 1 ≤ B →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K → |β₁| ≤ B → |β₂| ≤ B →
      ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ ≤ t₁ - s₁ → δ ≤ t₂ - s₂ →
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂)| ^ p ∂P) ≤
        ENNReal.ofReal (C * Real.exp (C * B ^ 4 * T) *
          (δ ^ (-3 * p / 2) * (K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) + |β₁ - β₂| ^ p)) := by
  intro p hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c, d, c₆, hc, hd, hc₆, hin⟩ := root_inputs.{u} p hp2
  obtain ⟨M, hM, hMB⟩ := normalized_chaos_positive_envelope.{u} p hp0
  set F : ℝ := ((Nat.ceil (3 * p)).factorial : ℝ) with hF
  have hF1 : 1 ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  set κ : ℝ := (2 ^ p) ^ 5 * (c + d) with hκ
  set W₁ : ℝ := c₆ * 2 ^ (p / 4) * F with hW₁
  set W₂ : ℝ := (2 ^ p) ^ 2 * (κ * (2 ^ p * 2 ^ p) * F) with hW₂
  refine ⟨2 ^ (p - 1) * (W₁ + W₂) * M + 1 + 2 * c₆ + 2 * M, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ hT hK hB hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ hβ₁ hβ₂ δ hδ hδ₁ hδ₂
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨I, hI, V, hV, hrep⟩ := field_family hZ
  obtain ⟨htime, hspace, htemperature', hmono⟩ := hin Ω P W hW I hI V hV
  obtain ⟨hd₁, hd₂, hk11, hk12, hk21, hk22⟩ :=
    box_bounds hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
  rw [pair_field hrep p s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂]
  have hT0 : 0 ≤ 2 * T := by linarith
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hδ.2]⟩
  -- the temperature move at endpoint 1, then the positions at temperature `β₂` (gap `δ/2`)
  have htemp := temp_bound hW hI hV hp2 hc₆ htemperature' hmono β₁ β₂ B (2 * T) s₁ y₁ t₁ x₁ h₁ hd₁
    hβ₁ hβ₂
  have hpos := (pos_bound hW hI hV hp2 hc hd htime hspace β₂ (2 * T) (2 * K) s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    (by linarith) (by linarith) h₁ h₂ hd₁ hd₂ hk11 hk12 hk21 hk22).2 (δ / 2) hδ2
    (by linarith) (by linarith)
  have hbB : |β₂| ^ p ≤ B ^ p := Real.rpow_le_rpow (abs_nonneg _) hβ₂ hp0.le
  have hpos' : ∫⁻ ω, ENNReal.ofReal |V β₂ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
      ENNReal.ofReal (κ * B ^ p * (δ / 2) ^ (-3 * p / 2) * ((2 * T) ^ p *
        (2 * K) ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2))) * env P V p B (2 * T) := by
    refine hpos.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmono β₂ B (2 * T) hT0 hβ₂))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbB (by positivity)) (by positivity)) (by positivity)
  have htri := tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) htemp hpos'
  -- the positive envelope at horizon `2T`
  have hroot : ∀ b r : ℝ, 0 ≤ r → HasChaosSeriesSum P I b
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V b 0 0 r 0) := fun b r hr => by
    simpa only [sub_zero] using hV b 0 0 r 0 hr
  have hD := hMB Ω P W hW I hI (fun b r => V b 0 0 r 0) hroot (2 * T) B hT0
  dsimp only at hD
  simp only [hpne, hpnlt, false_and, ↓reduceIte] at hD
  have hEnv : env P V p B (2 * T) ≤ ENNReal.ofReal (M * Real.exp (M * B ^ 4 * (2 * T))) :=
    hD.2.2
  refine htri.trans ((mul_le_mul' le_rfl hEnv).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- real bookkeeping
  obtain ⟨hL1, hTL, hBTL, hBL⟩ := scale_bounds (T := T) (B := B) hp0 hT hB
  set L := B ^ 4 * T with hL
  have hLexp : L ^ (3 * p) ≤ F * Real.exp L := rpow_le_factorial_mul_exp L (3 * p) hL1
  have hexpL : Real.exp L ≤ Real.exp ((1 + 2 * c₆) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hS : 0 ≤ |s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4) := by positivity
  have ha : c₆ * (2 * T) ^ (p / 4) * |β₁ - β₂| ^ p * Real.exp (c₆ * B ^ 4 * (2 * T)) ≤
      W₁ * Real.exp ((1 + 2 * c₆) * L) * |β₁ - β₂| ^ p := by
    have e1 : (2 * T) ^ (p / 4) = 2 ^ (p / 4) * T ^ (p / 4) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have e2 : Real.exp (c₆ * B ^ 4 * (2 * T)) = Real.exp (2 * c₆ * L) := by
      rw [hL]; ring_nf
    have e3 : Real.exp L * Real.exp (2 * c₆ * L) = Real.exp ((1 + 2 * c₆) * L) := by
      rw [← Real.exp_add]; ring_nf
    have hT4 : T ^ (p / 4) ≤ F * Real.exp L := hTL.trans hLexp
    rw [e1, e2, hW₁, ← e3]
    have := mul_le_mul_of_nonneg_left hT4 (by positivity : (0 : ℝ) ≤ c₆ * 2 ^ (p / 4))
    calc c₆ * (2 ^ (p / 4) * T ^ (p / 4)) * |β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)
        = (c₆ * 2 ^ (p / 4) * T ^ (p / 4)) * (|β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)) := by ring
      _ ≤ (c₆ * 2 ^ (p / 4) * (F * Real.exp L)) * (|β₁ - β₂| ^ p * Real.exp (2 * c₆ * L)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hcore : κ * B ^ p * ((2 * T) ^ p * (2 * K) ^ p *
        (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2)) ≤
      κ * (2 ^ p * 2 ^ p) * F * Real.exp ((1 + 2 * c₆) * L) *
        (K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2)) := by
    rw [doubled_scale (by linarith) (by linarith)]
    have hG : (1 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow (by norm_num) hp0.le)
    have h1 := fixed_real (κ := κ) (b := B ^ p) (Q := T ^ p * K ^ p)
      (R := |s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) (Y := |y₁ - y₂| ^ (p / 2))
      (X := |x₁ - x₂| ^ (p / 2)) (by positivity) (by positivity) hG (by positivity)
      (by positivity)
    refine h1.trans ?_
    have hB1 : B ^ p * (T ^ p * K ^ p) ≤ F * Real.exp L * K ^ p := by
      have := hBTL.trans hLexp
      calc B ^ p * (T ^ p * K ^ p) = (B ^ p * T ^ p) * K ^ p := by ring
        _ ≤ F * Real.exp L * K ^ p := mul_le_mul_of_nonneg_right this (by positivity)
    have hB2 : B ^ p ≤ F * Real.exp L := hBL.trans hLexp
    have hYX : 0 ≤ |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) := by positivity
    have k1 := mul_le_mul_of_nonneg_right hB1 hS
    have k2 := mul_le_mul_of_nonneg_right hB2 hYX
    have hFe : F * Real.exp L ≤ F * Real.exp ((1 + 2 * c₆) * L) :=
      mul_le_mul_of_nonneg_left hexpL (by linarith)
    have hQ0 : 0 ≤ K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
        |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) := by positivity
    have k3 := mul_le_mul_of_nonneg_right hFe hQ0
    have hκG : 0 ≤ κ * (2 ^ p * 2 ^ p) := by positivity
    calc κ * (2 ^ p * 2 ^ p) * B ^ p * (T ^ p * K ^ p *
          (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
            |x₁ - x₂| ^ (p / 2))
        = κ * (2 ^ p * 2 ^ p) * (B ^ p * (T ^ p * K ^ p) *
          (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
          B ^ p * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) := by ring
      _ ≤ κ * (2 ^ p * 2 ^ p) * (F * Real.exp L * K ^ p *
          (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
          F * Real.exp L * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add k1 k2) hκG
      _ = κ * (2 ^ p * 2 ^ p) * (F * Real.exp L) *
          (K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) := by ring
      _ ≤ κ * (2 ^ p * 2 ^ p) * (F * Real.exp ((1 + 2 * c₆) * L)) *
          (K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2)) := by
          rw [mul_assoc (κ * _), mul_assoc (κ * _)]
          exact mul_le_mul_of_nonneg_left k3 hκG
      _ = _ := by ring
  have hb : κ * B ^ p * (δ / 2) ^ (-3 * p / 2) * ((2 * T) ^ p * (2 * K) ^ p *
        (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
          |x₁ - x₂| ^ (p / 2)) ≤
      W₂ * Real.exp ((1 + 2 * c₆) * L) * (δ ^ (-3 * p / 2) * (K ^ p * (|s₁ - s₂| ^ (p / 4) +
        |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) := by
    have hE := half_gap_le hp0 hδ0
    calc κ * B ^ p * (δ / 2) ^ (-3 * p / 2) * ((2 * T) ^ p * (2 * K) ^ p *
          (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
            |x₁ - x₂| ^ (p / 2))
        = (δ / 2) ^ (-3 * p / 2) * (κ * B ^ p * ((2 * T) ^ p * (2 * K) ^ p *
          (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) + |y₁ - y₂| ^ (p / 2) +
            |x₁ - x₂| ^ (p / 2))) := by ring
      _ ≤ ((2 ^ p) ^ 2 * δ ^ (-3 * p / 2)) * (κ * (2 ^ p * 2 ^ p) * F *
          Real.exp ((1 + 2 * c₆) * L) * (K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) :=
          mul_le_mul hE hcore (by positivity) (by positivity)
      _ = _ := by rw [hW₂]; ring
  have hfin := joint_real (p := p) (hW₁ := by positivity) (hW₂ := by positivity) (hM := hM.le)
    (hc₆ := hc₆.le) (hL := by linarith) (hQ := by positivity) (hΔ := by positivity)
    (hE0 := by positivity) ha hb
    (show M * Real.exp (M * B ^ 4 * (2 * T)) ≤ M * Real.exp (2 * M * L) by
      rw [hL]; apply le_of_eq; ring_nf)
  refine hfin.trans (le_of_eq ?_)
  rw [hL]
  ring_nf

/-- The fixed-temperature CDRP coordinate increment estimate (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_fixed_increment_printed_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
      let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β)| ^ p ∂P) ≤
        ENNReal.ofReal (C * |β| ^ p *
          (T ^ p * K ^ p *
            (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * D := by
  intro p hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨c, d, _c₆, hc, hd, -, hin⟩ := root_inputs.{u} p hp2
  set κ : ℝ := (2 ^ p) ^ 5 * (c + d) with hκ
  refine ⟨κ * (2 ^ p * 2 ^ p), by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ D
  obtain ⟨I, hI, V, hV, hrep⟩ := field_family hZ
  obtain ⟨htime, hspace, -, -⟩ := hin Ω P W hW I hI V hV
  obtain ⟨hd₁, hd₂, hk11, hk12, hk21, hk22⟩ :=
    box_bounds hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
  have hD : D = env P V p β (2 * T) := env_field hrep p β (2 * T)
  rw [hD, pair_field hrep p s₁ y₁ t₁ x₁ β s₂ y₂ t₂ x₂ β h₁ h₂]
  have hpos := (pos_bound hW hI hV hp2 hc hd htime hspace β (2 * T) (2 * K) s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    (by linarith) (by linarith) h₁ h₂ hd₁ hd₂ hk11 hk12 hk21 hk22).1
  refine hpos.trans (ofReal_mul_le _ ?_)
  rw [doubled_scale (by linarith) (by linarith)]
  have hG : (1 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow (by norm_num) hp0.le)
  exact fixed_real (by positivity) (by positivity) hG (by positivity) (by positivity)

/-- The fixed-temperature CDRP coordinate increment estimate away from the time diagonal (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_fixed_gap_increment_printed_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
      ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ ≤ t₁ - s₁ → δ ≤ t₂ - s₂ →
      let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β)| ^ p ∂P) ≤
        ENNReal.ofReal (C * |β| ^ p * δ ^ (-3 * p / 2) *
          (T ^ p * K ^ p *
            (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * D := by
  intro p hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨c, d, _c₆, hc, hd, -, hin⟩ := root_inputs.{u} p hp2
  set κ : ℝ := (2 ^ p) ^ 5 * (c + d) with hκ
  refine ⟨κ * (2 ^ p) ^ 2 * (2 ^ p * 2 ^ p), by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ δ hδ hδ₁ hδ₂ D
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨I, hI, V, hV, hrep⟩ := field_family hZ
  obtain ⟨htime, hspace, -, -⟩ := hin Ω P W hW I hI V hV
  obtain ⟨hd₁, hd₂, hk11, hk12, hk21, hk22⟩ :=
    box_bounds hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
  have hD : D = env P V p β (2 * T) := env_field hrep p β (2 * T)
  rw [hD, pair_field hrep p s₁ y₁ t₁ x₁ β s₂ y₂ t₂ x₂ β h₁ h₂]
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hδ.2]⟩
  have hpos := (pos_bound hW hI hV hp2 hc hd htime hspace β (2 * T) (2 * K) s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    (by linarith) (by linarith) h₁ h₂ hd₁ hd₂ hk11 hk12 hk21 hk22).2 (δ / 2) hδ2
    (by linarith) (by linarith)
  refine hpos.trans (ofReal_mul_le _ ?_)
  rw [doubled_scale (by linarith) (by linarith)]
  have hG : (1 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow (by norm_num) hp0.le)
  have hcore := fixed_real (κ := κ) (b := |β| ^ p) (Q := T ^ p * K ^ p)
    (R := |s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) (Y := |y₁ - y₂| ^ (p / 2))
    (X := |x₁ - x₂| ^ (p / 2)) (by positivity) (by positivity) hG (by positivity)
    (by positivity)
  have hE := half_gap_le hp0 hδ0
  calc κ * |β| ^ p * (δ / 2) ^ (-3 * p / 2) * (2 ^ p * 2 ^ p *
        (T ^ p * K ^ p) * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
          |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))
      = (δ / 2) ^ (-3 * p / 2) * (κ * |β| ^ p * (2 ^ p * 2 ^ p *
        (T ^ p * K ^ p) * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
          |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) := by ring
    _ ≤ ((2 ^ p) ^ 2 * δ ^ (-3 * p / 2)) * (κ * (2 ^ p * 2 ^ p) * |β| ^ p *
        (T ^ p * K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
          |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) :=
        mul_le_mul hE hcore (by positivity) (by positivity)
    _ = _ := by ring


/-- The approved fixed-temperature interface follows from the printed coefficient
by monotonicity of the horizon power (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_fixed_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
      let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β)| ^ p ∂P) ≤
        ENNReal.ofReal (C * |β| ^ p *
          (T ^ (7 * p / 4) * K ^ p *
            (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * D := by
  intro p hp
  obtain ⟨C, hC, h⟩ := isRnField_coordinate_fixed_increment_printed_moment_le.{u} p hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ D
  have key := h Ω P W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK
    hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
  refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hp0 : 0 < p := by linarith
  gcongr
  linarith

/-- The approved fixed-temperature interface follows from the printed coefficient
by monotonicity of the horizon power (`prop:nogapbd`, amended L15). -/
theorem isRnField_coordinate_fixed_gap_increment_moment_le :
    ∀ p : ℝ, 14 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ)
        (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      1 ≤ T → 1 ≤ K →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K →
      ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ ≤ t₁ - s₁ → δ ≤ t₂ - s₂ →
      let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P
      (∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β) -
          Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β)| ^ p ∂P) ≤
        ENNReal.ofReal (C * |β| ^ p * δ ^ (-3 * p / 2) *
          (T ^ (7 * p / 4) * K ^ p *
            (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * D := by
  intro p hp
  obtain ⟨C, hC, h⟩ := isRnField_coordinate_fixed_gap_increment_printed_moment_le.{u} p hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK hs₁ ht₁ hs₂ ht₂
    hy₁ hx₁ hy₂ hx₂ δ hδ hδ₁ hδ₂ D
  have key := h Ω P W hW Z hZ T K β s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ hT hK
    hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂ δ hδ hδ₁ hδ₂
  refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hp0 : 0 < p := by linarith
  have hδ0 : 0 < δ := hδ.1
  gcongr
  linarith

end GreensCDRP
