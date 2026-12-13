module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Chaos.Positivity.ReciprocalModification
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Analysis.DenseReciprocalPositive
import GreensCDRP.Continuity.KCSets
import GreensCDRP.Continuity.KCRoundNest
import GreensCDRP.Continuity.OrderedBoxCharts
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Simultaneous positivity of the normalized field

Reciprocal modifications on countably many boxes give positivity of the supplied continuous
field on one event, as required in `prop:rncont`.
-/

open MeasureTheory

public section

namespace GreensCDRP

universe u

/-- Positivity on one event for every parameter of the same supplied continuous field. Source:
`prop:rncont`. -/
theorem isRnField_ae_positive :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t),
        0 < Z ω (⟨(s, y, t, x), h⟩, β) := by
  intro Ω _ P W hW Z hZ
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hZ' := hZ
  obtain ⟨-, I, hI, hpt⟩ := hZ'
  -- positivity at each fixed parameter
  have hposq : ∀ q : ↥timeOrderedQuadruples × ℝ, ∀ᵐ ω ∂P, 0 < Z ω q := by
    rintro ⟨⟨⟨s, y, t, x⟩, h⟩, β⟩
    obtain ⟨hlt, heq, -⟩ := hpt s y t x β h
    rcases (show s ≤ t from h).lt_or_eq with hst | hst
    · obtain ⟨V, hV, hZV⟩ := hlt hst
      obtain ⟨C, -, hM2⟩ := normalized_chaos_uniform_negative_moment.{u} 1 (max 1 |β|)
        (max 1 (t - s)) one_pos (lt_max_of_lt_left one_pos) (lt_max_of_lt_left one_pos)
      obtain ⟨h1, -⟩ := hM2 Ω P W hW I hI s y t x β V h (le_max_right _ _)
        (le_max_right _ _) hV
      filter_upwards [h1, hZV] with ω h1 h2
      rw [h2]
      exact h1
    · filter_upwards [heq hst] with ω hω
      rw [hω]
      exact one_pos
  -- one event per power-of-two box
  have hbox : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t),
      |s| ≤ (2 : ℝ) ^ n → |y| ≤ (2 : ℝ) ^ n → |t| ≤ (2 : ℝ) ^ n → |x| ≤ (2 : ℝ) ^ n →
      |β| ≤ (2 : ℝ) ^ n → 0 < Z ω (⟨(s, y, t, x), h⟩, β) := by
    intro n
    obtain ⟨Φ, hΦ, H, -, hH⟩ := isRnField_exists_box_reciprocal.{u} Ω P W hW Z hZ n
    obtain ⟨e, he, -⟩ := exists_ordered_box_kc_homeomorph n
    have := countable_kcDyadic_subtype 3 0
    have hev : ∀ᵐ ω ∂P, ∀ r : {r : ↥(kolmogorovChentsovIndexSet 3 0) // r.1 ∈ kolmogorovChentsovDyadicSet 3 0},
        H ω r.1 = (Z ω (Φ r.1))⁻¹ ∧ 0 < Z ω (Φ r.1) := by
      rw [ae_all_iff]
      intro r
      filter_upwards [hH r.1 r.2, hposq (Φ r.1)] with ω h1 h2
      exact ⟨h1, h2⟩
    let S : Set ↥(kolmogorovChentsovIndexSet 3 0) := {r | r.1 ∈ kolmogorovChentsovDyadicSet 3 0}
    have hScount : S.Countable := Set.countable_coe_iff.mp (countable_kcDyadic_subtype 3 0)
    have : Nonempty ↥(kolmogorovChentsovIndexSet 3 0) := ⟨⟨fun _ => 0, by simp [kolmogorovChentsovIndexSet]⟩⟩
    have hSdense : Dense S := dense_kcDyadicSet 3 0
    obtain ⟨d, hd⟩ := hScount.exists_eq_range hSdense.nonempty
    have hdense : DenseRange d := by
      rw [DenseRange, ← hd]
      exact hSdense
    have hdS : ∀ k, (d k).1 ∈ kolmogorovChentsovDyadicSet 3 0 := by
      intro k
      have : d k ∈ S := by
        rw [hd]
        exact Set.mem_range_self k
      exact this
    filter_upwards [hev] with ω hω
    intro s y t x β h hs hy ht hx hβ
    have key := positive_of_dense_continuous_reciprocal d hdense (fun r => Z ω (Φ r))
      (fun r => H ω r) ((Z ω).continuous.comp Φ.continuous) (H ω).continuous
      (fun k => (hω ⟨d k, hdS k⟩).2)
      (fun k => by
        rw [(hω ⟨d k, hdS k⟩).1]
        exact mul_inv_cancel₀ (hω ⟨d k, hdS k⟩).2.ne')
    let q : ↥timeOrderedQuadruples × ℝ := (⟨(s, y, t, x), h⟩, β)
    let r := e.symm ⟨q, ⟨hs, hy, ht, hx, hβ⟩⟩
    have hq : (e r).1 = q := by simp only [r, Homeomorph.apply_symm_apply]
    have hΦr : Φ r = q := by
      obtain ⟨h1, h2⟩ := hΦ r
      obtain ⟨h3, h4⟩ := he r
      apply Prod.ext
      · apply Subtype.ext
        rw [h1, ← h3, hq]
      · rw [h2, ← h4, hq]
    have := key r
    simp only [hΦr] at this
    exact this
  -- intersect over the boxes
  filter_upwards [ae_all_iff.mpr hbox] with ω hω
  intro s y t x β h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max |s| (max |y| (max |t| (max |x| |β|))))
    (by norm_num : (1 : ℝ) < 2)
  have hle : ∀ v : ℝ, v ≤ max |s| (max |y| (max |t| (max |x| |β|))) → v ≤ (2 : ℝ) ^ n :=
    fun v hv => hv.trans hn.le
  exact hω n s y t x β h (hle _ (le_max_left _ _))
    (hle _ ((le_max_left _ _).trans (le_max_right _ _)))
    (hle _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    (hle _ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)))
    (hle _ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)))

end GreensCDRP

end
