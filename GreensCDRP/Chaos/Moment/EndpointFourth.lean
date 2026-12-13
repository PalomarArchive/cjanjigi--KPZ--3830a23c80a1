module
public import GreensCDRP.Continuity.CoordinateEndpointBounds

/-! # CDRP full increments (`prop:nogapbd`), with the L15 time argument. -/
open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace GreensCDRP
open CoordinateBounds
universe u

/-- The CDRP full increment estimate, preserving its approved interface (`prop:nogapbd`, amended L15). -/
theorem normalized_chaos_increment_fourth_le :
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
        ∀ B : ℝ, 0 < B → ∀ β₁ ∈ Set.Icc (-B) B, ∀ β₂ ∈ Set.Icc (-B) B,
        ((∫⁻ ω, ENNReal.ofReal
            |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * K ^ p *
            (B ^ p * T ^ (2 * p) * A₁₄ +
              T ^ (p / 4) * Real.exp (C * B ^ 4 * T) * |β₁ - β₂| ^ p)) * D p B) ∧
        (∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ < t₁ - s₁ → δ < t₂ - s₂ →
          (∫⁻ ω, ENNReal.ofReal
              |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P) ≤
            ENNReal.ofReal (C * K ^ p *
              (B ^ p * T ^ (2 * p) * δ ^ (-3 * p / 2) * A₄ +
                T ^ (p / 4) * Real.exp (C * B ^ 4 * T) * |β₁ - β₂| ^ p)) * D p B) := by
  intro p hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c, d, c₆, hc, hd, hc₆, hin⟩ := root_inputs.{u} p hp2
  refine ⟨2 ^ p * (c₆ + (2 ^ p) ^ 5 * (c + d)), by positivity, ?_⟩
  intro Ω _ P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ T K X w D A₁₄ A₄ B hB β₁ hβ₁ β₂ hβ₂
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  obtain ⟨htime, hspace, htemperature', hmono⟩ := hin Ω P W hW I hI V hV
  -- the pair's horizon and spatial scale
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTτ₁ : t₁ - s₁ ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hTτ₂ : t₂ - s₂ ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK₁₁ : |x₁ - y₁| ≤ K :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hK₁₂ : |x₁ - y₂| ≤ K := le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hK₂₁ : |x₂ - y₁| ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hK₂₂ : |x₂ - y₂| ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))
  have hT0 : 0 ≤ T := by linarith
  have hβ₁' : |β₁| ≤ B := abs_le.mpr hβ₁
  have hβ₂' : |β₂| ≤ B := abs_le.mpr hβ₂
  have hDB : D p B = env P V p B T := by
    simp only [D, w, X, env, hpne, hpnlt, false_and, ↓reduceIte]
  have hLHS : ∫⁻ ω, ENNReal.ofReal |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P =
      ∫⁻ ω, ENNReal.ofReal |V β₁ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P := by
    simp only [X, add_sub_add_left_eq_sub]
  have hA₁₄ : A₁₄ = |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
      |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14) := rfl
  have hA₄ : A₄ = |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
      |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4) := rfl
  rw [hDB, hLHS, hA₁₄, hA₄]
  -- the temperature move at endpoint 1, then the positions at temperature `β₂`
  have htemp := temp_bound hW hI hV hp2 hc₆ htemperature' hmono β₁ β₂ B T s₁ y₁ t₁ x₁ h₁ hTτ₁ hβ₁' hβ₂'
  obtain ⟨hpos1, hpos2⟩ := combined_pos_bound hW hI hV hp2 hc hd htime hspace β₂ T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    hT1 hK1 h₁ h₂ hTτ₁ hTτ₂ hK₁₁ hK₁₂ hK₂₁ hK₂₂
  have hbB : |β₂| ^ p ≤ B ^ p := Real.rpow_le_rpow (abs_nonneg _) hβ₂' hp0.le
  have hEnv : env P V p β₂ T ≤ env P V p B T := hmono β₂ B T hT0 hβ₂'
  have hexp : Real.exp (c₆ * B ^ 4 * T) ≤
      Real.exp (2 ^ p * (c₆ + (2 ^ p) ^ 5 * (c + d)) * B ^ 4 * T) := by
    apply Real.exp_le_exp.mpr
    have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
    have hcC : c₆ ≤ 2 ^ p * (c₆ + (2 ^ p) ^ 5 * (c + d)) := by
      have h0 : 0 ≤ (2 ^ p) ^ 5 * (c + d) := by positivity
      nlinarith
    have hBT : 0 ≤ B ^ 4 * T := by positivity
    nlinarith
  have hKp : (1 : ℝ) ≤ K ^ p := Real.one_le_rpow hK1 hp0.le
  refine ⟨?_, fun δ hδ hδ₁ hδ₂ => ?_⟩
  · have hpos1' : ∫⁻ ω, ENNReal.ofReal |V β₂ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
        ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * B ^ p * T ^ (2 * p) * K ^ p *
          (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / 14) +
            |s₁ - s₂| ^ (p / 14))) * env P V p B T :=
      hpos1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) hEnv)
    refine (tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) htemp
      hpos1').trans (ofReal_mul_le _ ?_)
    have key := temperature_position_coefficients_le (p := p) (M := (2 ^ p) ^ 5 * (c + d)) (Kp := K ^ p) (Bp := B ^ p)
      (T2 := T ^ (2 * p)) (A := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
        |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14)) (T4 := T ^ (p / 4))
      (Δβ := |β₁ - β₂| ^ p) hc₆.le (by positivity) hKp (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) hexp
    linarith
  · have hδ0 : 0 < δ := hδ.1
    have hpos2' : ∫⁻ ω, ENNReal.ofReal |V β₂ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
        ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * B ^ p * T ^ (2 * p) * K ^ p *
          δ ^ (-3 * p / 2) * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
            |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4))) * env P V p B T :=
      (hpos2 δ hδ hδ₁ hδ₂).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) hEnv)
    refine (tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) htemp
      hpos2').trans (ofReal_mul_le _ ?_)
    have key := temperature_position_coefficients_le (p := p) (M := (2 ^ p) ^ 5 * (c + d)) (Kp := K ^ p) (Bp := B ^ p)
      (T2 := T ^ (2 * p)) (A := δ ^ (-3 * p / 2) * (|y₁ - y₂| ^ (p / 2) +
        |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4))) (T4 := T ^ (p / 4))
      (Δβ := |β₁ - β₂| ^ p) hc₆.le (by positivity) hKp (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) hexp
    linarith


end GreensCDRP
