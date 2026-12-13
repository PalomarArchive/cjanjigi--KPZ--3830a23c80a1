module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
import Mathlib.Tactic

/-!
# The exponent comparison for `cor:growth`(iv)

The comparison in arXiv:2208.11255v3, lines 1096–1106, with the L14 amendment:
split pairs according to whether every coordinate difference is at most one.
-/

@[expose] public section
namespace GreensCDRP
open scoped ENNReal

/-- A positive power of a nonnegative number vanishes only at zero. -/
private theorem gap_rpow_pos_iff {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) :
    0 < d ^ a ↔ 0 < d := by
  constructor
  · intro h
    rcases hd.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow ha.ne'] at h
      exact absurd h (lt_irrefl 0)
    · exact h0
  · intro h
    exact Real.rpow_pos_of_pos h a

/-- On coordinate differences at most one, the weaker denominator is larger. -/
private theorem gap_small_den_compare {d₁ d₂ d₃ d₄ d₅ a a' g g' e e' : ℝ}
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (h₃ : 0 ≤ d₃) (h₄ : 0 ≤ d₄) (h₅ : 0 ≤ d₅)
    (k₁ : d₁ ≤ 1) (k₂ : d₂ ≤ 1) (k₃ : d₃ ≤ 1) (k₄ : d₄ ≤ 1) (k₅ : d₅ ≤ 1)
    (ha : 0 < a) (haa : a ≤ a') (hg : 0 < g) (hgg : g ≤ g')
    (he : 0 < e) (hee : e ≤ e') :
    d₁ ^ a' + d₂ ^ a' + d₃ ^ g' + d₄ ^ g' + d₅ ^ e' ≤
        d₁ ^ a + d₂ ^ a + d₃ ^ g + d₄ ^ g + d₅ ^ e ∧
      (0 < d₁ ^ a + d₂ ^ a + d₃ ^ g + d₄ ^ g + d₅ ^ e →
        0 < d₁ ^ a' + d₂ ^ a' + d₃ ^ g' + d₄ ^ g' + d₅ ^ e') := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hg' : 0 < g' := lt_of_lt_of_le hg hgg
  have he' : 0 < e' := lt_of_lt_of_le he hee
  refine ⟨?_, ?_⟩
  · exact add_le_add (add_le_add (add_le_add (add_le_add
      (Real.rpow_le_rpow_of_exponent_ge' h₁ k₁ ha.le haa)
      (Real.rpow_le_rpow_of_exponent_ge' h₂ k₂ ha.le haa))
      (Real.rpow_le_rpow_of_exponent_ge' h₃ k₃ hg.le hgg))
      (Real.rpow_le_rpow_of_exponent_ge' h₄ k₄ hg.le hgg))
      (Real.rpow_le_rpow_of_exponent_ge' h₅ k₅ he.le hee)
  · intro hpos
    have m₁ := Real.rpow_nonneg h₁ a'
    have m₂ := Real.rpow_nonneg h₂ a'
    have m₃ := Real.rpow_nonneg h₃ g'
    have m₄ := Real.rpow_nonneg h₄ g'
    have m₅ := Real.rpow_nonneg h₅ e'
    by_contra hle
    have hle' := not_lt.1 hle
    have z₁ : ¬ 0 < d₁ := fun h => by
      have := (gap_rpow_pos_iff h₁ ha').2 h; linarith only [hle', m₂, m₃, m₄, m₅, this]
    have z₂ : ¬ 0 < d₂ := fun h => by
      have := (gap_rpow_pos_iff h₂ ha').2 h; linarith only [hle', m₁, m₃, m₄, m₅, this]
    have z₃ : ¬ 0 < d₃ := fun h => by
      have := (gap_rpow_pos_iff h₃ hg').2 h; linarith only [hle', m₁, m₂, m₄, m₅, this]
    have z₄ : ¬ 0 < d₄ := fun h => by
      have := (gap_rpow_pos_iff h₄ hg').2 h; linarith only [hle', m₁, m₂, m₃, m₅, this]
    have z₅ : ¬ 0 < d₅ := fun h => by
      have := (gap_rpow_pos_iff h₅ he').2 h; linarith only [hle', m₁, m₂, m₃, m₄, this]
    have y₁ : d₁ ^ a ≤ 0 := not_lt.1 fun h => z₁ ((gap_rpow_pos_iff h₁ ha).1 h)
    have y₂ : d₂ ^ a ≤ 0 := not_lt.1 fun h => z₂ ((gap_rpow_pos_iff h₂ ha).1 h)
    have y₃ : d₃ ^ g ≤ 0 := not_lt.1 fun h => z₃ ((gap_rpow_pos_iff h₃ hg).1 h)
    have y₄ : d₄ ^ g ≤ 0 := not_lt.1 fun h => z₄ ((gap_rpow_pos_iff h₄ hg).1 h)
    have y₅ : d₅ ^ e ≤ 0 := not_lt.1 fun h => z₅ ((gap_rpow_pos_iff h₅ he).1 h)
    linarith only [hpos, y₁, y₂, y₃, y₄, y₅]

/-- In the amended comparison of `cor:growth`(iv), the weaker Hölder seminorm is bounded
by the maximum of twice the value supremum and the stronger Hölder seminorm. -/
theorem holderSYTXB_le_max_sup (Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ)) (f : ↥Γ → ℝ)
    {α γ η α' γ' η' : ℝ} (hα : 0 < α) (hαα : α ≤ α')
    (hγ : 0 < γ) (hγγ : γ ≤ γ') (hη : 0 < η) (hηη : η ≤ η') :
    endpointInverseTemperatureHolderSeminorm α γ η Γ f ≤
      max (2 * ⨆ p : ↥Γ, ENNReal.ofReal |f p|) (endpointInverseTemperatureHolderSeminorm α' γ' η' Γ f) := by
  delta endpointInverseTemperatureHolderSeminorm
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  let d₁ := |p.1.1.2.2.1 - q.1.1.2.2.1|
  let d₂ := |p.1.1.1 - q.1.1.1|
  let d₃ := |p.1.1.2.2.2 - q.1.1.2.2.2|
  let d₄ := |p.1.1.2.1 - q.1.1.2.1|
  let d₅ := |p.1.2 - q.1.2|
  let D := d₁ ^ α + d₂ ^ α + d₃ ^ γ + d₄ ^ γ + d₅ ^ η
  have n₁ : 0 ≤ d₁ ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have n₂ : 0 ≤ d₂ ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have n₃ : 0 ≤ d₃ ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have n₄ : 0 ≤ d₄ ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have n₅ : 0 ≤ d₅ ^ η := Real.rpow_nonneg (abs_nonneg _) _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  -- L14, source 1096–1100: small coordinate differences compare the denominators directly.
  by_cases hsmall : d₁ ≤ 1 ∧ d₂ ≤ 1 ∧ d₃ ≤ 1 ∧ d₄ ≤ 1 ∧ d₅ ≤ 1
  · obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := hsmall
    obtain ⟨hcmp, hpos⟩ := gap_small_den_compare (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) k₁ k₂ k₃ k₄ k₅ hα hαα hγ hγγ hη hηη
    apply le_max_of_le_right
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl)))
    rcases hD.eq_or_lt with hzero | hposD
    · change |f p - f q| / D ≤ _
      rw [← hzero, div_zero]
      exact div_nonneg (abs_nonneg _) (by positivity)
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (hpos hposD) hcmp
  -- L14: one large coordinate makes the denominator at least one.
  · have hone : 1 ≤ D := by
      by_contra hlt
      have hDlt : D < 1 := lt_of_not_ge hlt
      apply hsmall
      have k₁ : d₁ ≤ 1 := by
        by_contra h; have := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hα.le
        dsimp only [D] at hDlt; linarith only [this, n₂, n₃, n₄, n₅, hDlt]
      have k₂ : d₂ ≤ 1 := by
        by_contra h; have := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hα.le
        dsimp only [D] at hDlt; linarith only [this, n₁, n₃, n₄, n₅, hDlt]
      have k₃ : d₃ ≤ 1 := by
        by_contra h; have := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hγ.le
        dsimp only [D] at hDlt; linarith only [this, n₁, n₂, n₄, n₅, hDlt]
      have k₄ : d₄ ≤ 1 := by
        by_contra h; have := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hγ.le
        dsimp only [D] at hDlt; linarith only [this, n₁, n₂, n₃, n₅, hDlt]
      have k₅ : d₅ ≤ 1 := by
        by_contra h; have := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hη.le
        dsimp only [D] at hDlt; linarith only [this, n₁, n₂, n₃, n₄, hDlt]
      exact ⟨k₁, k₂, k₃, k₄, k₅⟩
    apply le_max_of_le_left
    calc ENNReal.ofReal (|f p - f q| / D)
        ≤ ENNReal.ofReal |f p - f q| :=
          ENNReal.ofReal_le_ofReal (div_le_self (abs_nonneg _) hone)
      _ ≤ ENNReal.ofReal (|f p| + |f q|) := ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ = ENNReal.ofReal |f p| + ENNReal.ofReal |f q| := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ (⨆ r : ↥Γ, ENNReal.ofReal |f r|) + ⨆ r : ↥Γ, ENNReal.ofReal |f r| :=
        add_le_add (le_iSup (fun r : ↥Γ => ENNReal.ofReal |f r|) p)
          (le_iSup (fun r : ↥Γ => ENNReal.ofReal |f r|) q)
      _ = 2 * ⨆ r : ↥Γ, ENNReal.ofReal |f r| := (two_mul _).symm

end GreensCDRP
end
