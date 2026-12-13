module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ENNReal

public section
namespace GreensCDRP
universe u

private theorem rpow_four (r : ℝ) : r ^ (4 : ℝ) = r ^ (4 : ℕ) := by
  norm_num

/-- Deterministic core of `cor:growth`(iii) ⇒ `rem:nogo`, at one realization and one window. -/
theorem exists_poly_bounds_of_box_growth (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (T B : ℝ)
    (h1 : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|)) atTop (𝓝 0))
    (h2 : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        (fun r : ℝ => if r ≤ 0 then (∞ : ℝ≥0∞) else ENNReal.ofReal |r| ^ (-1 : ℝ))
          (z (⟨q.1.1, q.2.1.1⟩, q.1.2)))) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
        β ∈ Set.Icc (-B) B →
        C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ z (⟨(s, y, t, x), h⟩, β) ∧
          z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.1
    ((h1.eventually (Iio_mem_nhds zero_lt_one)).and (h2.eventually (Iio_mem_nhds zero_lt_one)))
  set K₀ := max K₁ 1 with hK₀def
  have hK₀ : 1 ≤ K₀ := le_max_right _ _
  refine ⟨K₀ ^ 4, by positivity, ?_⟩
  intro s y t x β h hs ht hβ
  simp only [rpow_four]
  set K := max K₀ (max |x| |y|) with hKdef
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (hK₀.trans hKK₀)
  have hxK : |x| ≤ K := (le_max_left |x| |y|).trans (le_max_right _ _)
  have hyK : |y| ≤ K := (le_max_right |x| |y|).trans (le_max_right _ _)
  have hmem : ((s, y, t, x), β) ∈ timeSpaceBox T K ×ˢ Set.Icc (-B) B :=
    ⟨⟨h, hs, ht, abs_le.1 hyK, abs_le.1 hxK⟩, hβ⟩
  let q₀ : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) := ⟨((s, y, t, x), β), hmem⟩
  obtain ⟨hlt1, hlt2⟩ := hK₁ K ((le_max_left K₁ 1).trans hKK₀)
  have hk : 0 < K ^ (-4 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hk4 : 0 < K ^ 4 := by positivity
  have hkinv : K ^ (-4 : ℝ) = (K ^ 4)⁻¹ := by
    rw [Real.rpow_neg hKpos.le, rpow_four]
  -- the quartic bound on `K`
  have hK4 : K ^ 4 ≤ K₀ ^ 4 * (1 + |x| ^ 4 + |y| ^ 4) := by
    have hx4 : 0 ≤ |x| ^ 4 := by positivity
    have hy4 : 0 ≤ |y| ^ 4 := by positivity
    have h0 : 0 ≤ K₀ ^ 4 := by positivity
    have hsum : K ^ 4 ≤ K₀ ^ 4 + |x| ^ 4 + |y| ^ 4 := by
      rcases max_cases K₀ (max |x| |y|) with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hKdef, hm]; linarith
      · rw [hKdef, hm]
        rcases max_cases |x| |y| with ⟨hm', -⟩ | ⟨hm', -⟩
        · rw [hm']; linarith
        · rw [hm']; linarith
    have h1K : 1 ≤ K₀ ^ 4 := one_le_pow₀ hK₀
    nlinarith [mul_le_mul_of_nonneg_right h1K hx4, mul_le_mul_of_nonneg_right h1K hy4]
  -- upper bound
  have hup : |z (⟨(s, y, t, x), h⟩, β)| < K ^ 4 := by
    have hle : ENNReal.ofReal |z (⟨(s, y, t, x), h⟩, β)| ≤
        ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
          ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)| :=
      le_iSup (fun q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) =>
        ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|) q₀
    have h3 : ENNReal.ofReal (K ^ (-4 : ℝ) * |z (⟨(s, y, t, x), h⟩, β)|) < 1 := by
      rw [ENNReal.ofReal_mul hk.le]
      exact lt_of_le_of_lt (mul_le_mul_right hle _) hlt1
    have h4 := (ENNReal.ofReal_lt_one).1 h3
    rw [hkinv] at h4
    have h5 := mul_lt_mul_of_pos_left h4 hk4
    rwa [← mul_assoc, mul_inv_cancel₀ hk4.ne', one_mul, mul_one] at h5
  -- lower bound: first positivity, then the reciprocal
  have hle2 : (if z (⟨(s, y, t, x), h⟩, β) ≤ 0 then (∞ : ℝ≥0∞)
      else ENNReal.ofReal |z (⟨(s, y, t, x), h⟩, β)| ^ (-1 : ℝ)) ≤
      ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        (fun r : ℝ => if r ≤ 0 then (∞ : ℝ≥0∞) else ENNReal.ofReal |r| ^ (-1 : ℝ))
          (z (⟨q.1.1, q.2.1.1⟩, q.1.2)) :=
    le_iSup (fun q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) =>
      (fun r : ℝ => if r ≤ 0 then (∞ : ℝ≥0∞) else ENNReal.ofReal |r| ^ (-1 : ℝ))
        (z (⟨q.1.1, q.2.1.1⟩, q.1.2))) q₀
  have hpos : 0 < z (⟨(s, y, t, x), h⟩, β) := by
    by_contra hn
    rw [ite_eq_left (not_lt.1 hn)] at hle2
    have : ENNReal.ofReal (K ^ (-4 : ℝ)) * ∞ < 1 :=
      lt_of_le_of_lt (mul_le_mul_right hle2 _) hlt2
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hk).ne'] at this
    exact absurd this (not_lt.2 le_top)
  rw [ite_eq_right (not_le.2 hpos), abs_of_pos hpos, ENNReal.rpow_neg_one,
    ← ENNReal.ofReal_inv_of_pos hpos] at hle2
  have hrec : (z (⟨(s, y, t, x), h⟩, β))⁻¹ < K ^ 4 := by
    have h3 : ENNReal.ofReal (K ^ (-4 : ℝ) * (z (⟨(s, y, t, x), h⟩, β))⁻¹) < 1 := by
      rw [ENNReal.ofReal_mul hk.le]
      exact lt_of_le_of_lt (mul_le_mul_right hle2 _) hlt2
    have h4 := (ENNReal.ofReal_lt_one).1 h3
    rw [hkinv] at h4
    have h5 := mul_lt_mul_of_pos_left h4 hk4
    rwa [← mul_assoc, mul_inv_cancel₀ hk4.ne', one_mul, mul_one] at h5
  have hw : 0 < 1 + |x| ^ 4 + |y| ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · rw [← mul_inv]
    have h6 : (K₀ ^ 4 * (1 + |x| ^ 4 + |y| ^ 4))⁻¹ ≤ (K ^ 4)⁻¹ :=
      inv_anti₀ hk4 hK4
    have h7 : (K ^ 4)⁻¹ < z (⟨(s, y, t, x), h⟩, β) := (inv_lt_comm₀ hpos hk4).1 hrec
    linarith
  · linarith [le_abs_self (z (⟨(s, y, t, x), h⟩, β))]



end GreensCDRP
end
