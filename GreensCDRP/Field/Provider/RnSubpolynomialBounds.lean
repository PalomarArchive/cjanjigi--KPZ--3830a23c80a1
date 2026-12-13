module

public import GreensCDRP.Continuity.MeshGrowth
import Mathlib.Tactic

/-! Two-sided spatial growth for the CDRP field, using D3 and `cor:growth`. -/

@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory Set
open scoped ENNReal Topology
universe u

/-- D3 / `cor:growth`: one event supports every positive spatial exponent,
uniformly on compact time and temperature windows. -/
theorem normalizedGreenField_subpolynomial_bounds_ae_provider
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B ε : ℝ, 0 < T → 0 < B → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
        β ∈ Set.Icc (-B) B → C⁻¹ * (1 + |x| ^ ε + |y| ^ ε)⁻¹ ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
          Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ ε + |y| ^ ε) := by
  classical
  -- Intersect countably many windows and exponents before choosing real parameters.
  have hall : ∀ᵐ ω ∂P, ∀ T B j : ℕ, 2 ≤ T → 2 ≤ B →
      ∀ᶠ n : ℕ in atTop,
        ∀ p : ↥(timeSpaceBox T ((2 : ℝ)^n) ×ˢ Icc (-(B : ℝ)) B),
          ((2 : ℝ)^n)^(-(1 / ((j : ℝ) + 1))) ≤
              Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2) ∧
          Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2) ≤ ((2 : ℝ)^n)^(1 / ((j : ℝ) + 1)) + 1 := by
    simp only [ae_all_iff]
    intro T B j hT hB
    exact rnField_eventually_box_bounds_provider Ω P W hW Z hZ T B hT hB
      (1 / ((j : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity)).mpr (by norm_cast; omega))
  filter_upwards [hall] with ω hω
  intro T B ε _ _ hε
  obtain ⟨T', hT'⟩ := exists_nat_gt (max T 2)
  obtain ⟨B', hB'⟩ := exists_nat_gt (max B 2)
  have hTT : T ≤ (T' : ℝ) := (le_max_left _ _).trans hT'.le
  have hBB : B ≤ (B' : ℝ) := (le_max_left _ _).trans hB'.le
  have hT2 : 2 ≤ T' := by exact_mod_cast (lt_of_le_of_lt (le_max_right T 2) hT').le
  have hB2 : 2 ≤ B' := by exact_mod_cast (lt_of_le_of_lt (le_max_right B 2) hB').le
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let e : ℝ := 1 / ((j : ℝ) + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have heε : e ≤ ε := hj.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω T' B' j hT2 hB2)
  let A : ℝ := ((2 : ℝ)^N * 2)^e
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A + 1, by positivity, ?_⟩
  intro s y t x β h hs ht hβ
  -- Select a dyadic box covering both endpoints and the eventual-bound threshold.
  let R : ℝ := max 1 (max |x| |y|)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hR (by norm_num : (1 : ℝ) < 2)
  let n := max N (m + 1)
  have hn : N ≤ n := le_max_left _ _
  have hcover : R ≤ (2 : ℝ)^n := hm'.le.trans
    (pow_le_pow_right₀ (by norm_num) (le_max_right N (m + 1)))
  have hk : 0 < (2 : ℝ)^n := by positivity
  have hp : (s,y,t,x) ∈ timeSpaceBox T' ((2 : ℝ)^n) := by
    refine ⟨h, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [hs.1]
    · exact hs.2.trans hTT
    · linarith [ht.1]
    · exact ht.2.trans hTT
    · exact abs_le.mp ((le_max_right |x| |y|).trans ((le_max_right 1 _).trans hcover))
    · exact abs_le.mp ((le_max_left |x| |y|).trans ((le_max_right 1 _).trans hcover))
  have hb : β ∈ Icc (-(B' : ℝ)) B' := ⟨by linarith [hβ.1], hβ.2.trans hBB⟩
  obtain ⟨hlow, hup⟩ := hN n hn ⟨((s,y,t,x),β),hp,hb⟩
  -- Compare the chosen dyadic radius to the spatial weight.
  have hkn : (2 : ℝ)^n ≤ (2 : ℝ)^N * 2 * R := by
    have hnm : n ≤ N + (m + 1) := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    calc
      (2 : ℝ)^n ≤ (2 : ℝ)^(N + (m + 1)) := pow_le_pow_right₀ (by norm_num) hnm
      _ = (2 : ℝ)^N * 2 * (2 : ℝ)^m := by rw [pow_add, pow_succ]; ring
      _ ≤ (2 : ℝ)^N * 2 * R := by gcongr
  have hweight : R^e ≤ 1 + |x|^ε + |y|^ε := by
    rcases le_total (max |x| |y|) 1 with hr | hr
    · have hR1 : R = 1 := max_eq_left hr
      rw [hR1, Real.one_rpow]
      linarith only [Real.rpow_nonneg (abs_nonneg x) ε, Real.rpow_nonneg (abs_nonneg y) ε]
    · have hReq : R = max |x| |y| := max_eq_right hr
      have hpow : R^e ≤ R^ε := Real.rpow_le_rpow_of_exponent_le hR heε
      rcases le_total |x| |y| with hxy | hxy
      · rw [hReq, max_eq_right hxy] at hpow ⊢
        exact hpow.trans (by linarith only [Real.rpow_nonneg (abs_nonneg x) ε])
      · rw [hReq, max_eq_left hxy] at hpow ⊢
        exact hpow.trans (by linarith only [Real.rpow_nonneg (abs_nonneg y) ε])
  have hw : 0 < 1 + |x|^ε + |y|^ε := by positivity
  have hbound : ((2 : ℝ)^n)^e ≤ A * (1 + |x|^ε + |y|^ε) := by
    calc
      ((2 : ℝ)^n)^e ≤ ((2 : ℝ)^N * 2 * R)^e := Real.rpow_le_rpow hk.le hkn he.le
      _ = A * R^e := Real.mul_rpow (by positivity) hRpos.le
      _ ≤ A * (1 + |x|^ε + |y|^ε) := mul_le_mul_of_nonneg_left hweight hA.le
  have hweight1 : 1 ≤ 1 + |x|^ε + |y|^ε := by
    linarith only [Real.rpow_nonneg (abs_nonneg x) ε, Real.rpow_nonneg (abs_nonneg y) ε]
  have hbound' : ((2 : ℝ)^n)^e + 1 ≤ (A + 1) * (1 + |x|^ε + |y|^ε) := by
    nlinarith only [hbound, hweight1]
  constructor
  · have hden : 0 < ((2 : ℝ)^n)^e := Real.rpow_pos_of_pos hk _
    have hi : ((A + 1) * (1 + |x|^ε + |y|^ε))⁻¹ ≤ (((2 : ℝ)^n)^e)⁻¹ :=
      inv_anti₀ hden (hbound.trans (by nlinarith only [hw]))
    rw [mul_inv] at hi
    exact hi.trans (by simpa only [Real.rpow_neg hk.le] using hlow)
  · exact hup.trans hbound'

end GreensCDRP
end
