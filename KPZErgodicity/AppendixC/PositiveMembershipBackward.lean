module

public import KPZErgodicity.AppendixC.PositiveMembershipForward
public import KPZErgodicity.Frozen.AppendixC.InitialData.LocallyBoundedLog
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Stationary cone conditions from positive-ray and opposite-tail asymptotics. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter
open scoped Topology

private theorem right_tail
    (g : ℝ → PositiveReal) («λ» : ℝ)
    (ht : Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 «λ»)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x →
      |Real.log (g x : ℝ) - «λ» * x| ≤ ε * x := by
  -- Convert the positive-ray limit to a uniform tail bound.
  have he := ht.eventually (Metric.ball_mem_nhds «λ» hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (show ∀ᶠ x : ℝ in atTop,
      ∀ hx : 0 < x, |Real.log (g x : ℝ) / x - «λ»| < ε from by
    have he' := eventually_comap.mp he
    filter_upwards [he'] with x hx hxp
    exact hx ⟨x, hxp⟩ rfl)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hx)
  have hh := hR x ((le_max_left R 1).trans hx) hxp
  have heq : Real.log (g x : ℝ) / x - «λ» =
      (Real.log (g x : ℝ) - «λ» * x) / x := by field_simp
  rw [heq, abs_div, abs_of_pos hxp] at hh
  exact ((div_lt_iff₀ hxp).mp hh).le

private theorem compact_upper
    (g : ℝ → PositiveReal) (hl : locally_bounded_log g)
    (μ R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |x| ≤ R → Real.log (g x : ℝ) - μ * x ≤ M := by
  -- Local boundedness controls the remaining compact interval.
  obtain ⟨C, hC⟩ := hl (Set.Icc (-R) R) isCompact_Icc
  refine ⟨|C| + |μ| * R, add_nonneg (abs_nonneg C) (mul_nonneg (abs_nonneg μ) hR), ?_⟩
  intro x hx
  have hc := hC x (abs_le.mp hx)
  have hm := mul_le_mul_of_nonneg_left hx (abs_nonneg μ)
  have ha : -(μ * x) ≤ |μ| * |x| := by
    simpa only [abs_mul] using neg_le_abs (μ * x)
  linarith [le_abs_self C, le_abs_self (Real.log (g x : ℝ))]

private theorem normalized_upper
    (g : ℝ → PositiveReal) (μ : ℝ) (S : Set ℝ)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ S, Real.log (g x : ℝ) - μ * x ≤ M + ε * |x|) :
    limsup (fun r : NegativeReal => ⨆ (x : ℝ) (_ : x ∈ S),
      (((Real.log (g x : ℝ) - μ * x) / (|(r : ℝ)| + |x|) : ℝ) : EReal))
      negativeInfinity ≤ 0 := by
  by_contra hn
  obtain ⟨b, hb0, hbl⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
  have hbpos : 0 < b := EReal.coe_lt_coe_iff.mp hb0
  -- Absorb the compact constant into the large time denominator.
  obtain ⟨M, hM, hbound⟩ := hb (b / 2) (by linarith)
  have he : ∀ᶠ r : NegativeReal in negativeInfinity, M / (b / 2) ≤ |(r : ℝ)| := by
    have ht := (show Tendsto (fun r : NegativeReal => (r : ℝ)) negativeInfinity atBot from tendsto_comap).eventually
      (eventually_le_atBot (-(M / (b / 2))))
    filter_upwards [ht] with r hr
    rw [abs_of_neg r.property]
    linarith
  have hs : ∀ᶠ r : NegativeReal in negativeInfinity,
      (⨆ (x : ℝ) (_ : x ∈ S),
        (((Real.log (g x : ℝ) - μ * x) / (|(r : ℝ)| + |x|) : ℝ) : EReal)) ≤ b := by
    filter_upwards [he] with r hr
    refine iSup_le fun x => iSup_le fun hx => EReal.coe_le_coe ?_
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg
      (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x))).mpr
    have hm : M ≤ b / 2 * |(r : ℝ)| := by
      simpa only [mul_comm] using (div_le_iff₀ (by linarith : 0 < b / 2)).mp hr
    have hx0 := abs_nonneg x
    have hr0 := abs_nonneg (r : ℝ)
    nlinarith [hbound x hx]
  exact (not_le_of_gt hbl) (limsup_le_of_le (by isBoundedDefault) hs)

private theorem same_sign_upper
    (g : ℝ → PositiveReal) (hl : locally_bounded_log g) («λ» : ℝ)
    (ht : Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 «λ»)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Ici (0 : ℝ), Real.log (g x : ℝ) - «λ» * x ≤ M + ε * |x| := by
  intro ε hε
  obtain ⟨R, hR, htR⟩ := right_tail g «λ» ht ε hε
  obtain ⟨M, hM, hc⟩ := compact_upper g hl «λ» R hR.le
  refine ⟨M, hM, ?_⟩
  intro x hx
  -- Join the positive tail estimate to the compact bound.
  by_cases hxR : R ≤ x
  · have hh := (le_abs_self (Real.log (g x : ℝ) - «λ» * x)).trans (htR x hxR)
    rw [abs_of_nonneg hx]
    linarith
  · have hh := hc x (by rw [abs_of_nonneg hx]; exact (not_le.mp hxR).le)
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x)))

private theorem opposite_sign_upper
    (g : ℝ → PositiveReal) (hl : locally_bounded_log g) (μ : ℝ)
    (ht : limsup (fun x : NegativeReal =>
      ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity < (-μ : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Iic (0 : ℝ), Real.log (g x : ℝ) - μ * x ≤ M + ε * |x| := by
  intro ε hε
  -- The fixed opposite-tail slope dominates the remote negative tail.
  have he := eventually_lt_of_limsup_lt ht
  have he' := eventually_comap.mp he
  obtain ⟨R, hR⟩ := eventually_atBot.mp he'
  let T := max (-R) 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M, hM, hc⟩ := compact_upper g hl μ T hT.le
  refine ⟨M, hM, ?_⟩
  intro x hx
  by_cases hxt : x ≤ -T
  · have hxn : x < 0 := lt_of_le_of_lt hxt (neg_neg_of_pos hT)
    have hxR : x ≤ R := by
      have := le_max_left (-R) 1
      dsimp [T] at hxt
      linarith
    have hh := EReal.coe_lt_coe_iff.mp (hR x hxR ⟨x, hxn⟩ rfl)
    have hh' := (div_lt_iff₀ (abs_pos.mpr (ne_of_lt hxn))).mp hh
    rw [abs_of_neg hxn] at hh'
    have : Real.log (g x : ℝ) - μ * x ≤ 0 := by nlinarith only [hh']
    exact this.trans (add_nonneg hM (mul_nonneg hε.le (abs_nonneg x)))
  · have hh := hc x (by rw [abs_of_nonpos hx]; linarith)
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x)))

private theorem cone_lower
    (g : ℝ → PositiveReal) («λ» δ : ℝ) (hδ : 0 < δ) (hδl : δ < «λ»)
    (ht : Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 «λ»)) :
    w1 (stationaryDatum g) «λ» δ := by
  change 0 ≤ liminf _ negativeInfinity
  by_contra hn
  obtain ⟨b, hlb, hb0⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
  have hbneg : b < 0 := EReal.coe_lt_coe_iff.mp hb0
  let ε := -b / («λ» + δ)
  have hlp : 0 < «λ» + δ := by linarith
  have hε : 0 < ε := div_pos (neg_pos.mpr hbneg) hlp
  obtain ⟨R, hR, htail⟩ := right_tail g «λ» ht ε hε
  have he : ∀ᶠ r : NegativeReal in negativeInfinity, R / («λ» - δ) ≤ |(r : ℝ)| := by
    have ht' := (show Tendsto (fun r : NegativeReal => (r : ℝ)) negativeInfinity atBot from tendsto_comap).eventually
      (eventually_le_atBot (-(R / («λ» - δ))))
    filter_upwards [ht'] with r hr
    rw [abs_of_neg r.property]
    linarith
  -- The whole cone eventually lies in the positive tail.
  have hb : (b : EReal) ≤ liminf (fun r : NegativeReal =>
      ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
        ⨅ (x : ℝ) (_ : |x / (r : ℝ) + «λ»| ≤ δ),
          ((Real.log (g x : ℝ) - «λ» * x : ℝ) : EReal)) negativeInfinity := by
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [he] with r hr
    have hrp : 0 < |(r : ℝ)| := abs_pos.mpr (ne_of_lt r.property)
    have hlow : ((b * |(r : ℝ)| : ℝ) : EReal) ≤
        ⨅ (x : ℝ) (_ : |x / (r : ℝ) + «λ»| ≤ δ),
          ((Real.log (g x : ℝ) - «λ» * x : ℝ) : EReal) := by
      refine le_iInf fun x => le_iInf fun hx => EReal.coe_le_coe ?_
      have hcone := abs_le.mp hx
      have hxlo : («λ» - δ) * |(r : ℝ)| ≤ x := by
        have hh := (div_le_iff_of_neg r.property).mp (show x / (r : ℝ) ≤ δ - «λ» by linarith only [hcone.2])
        rw [abs_of_neg r.property]
        nlinarith only [hh]
      have hxhi : x ≤ («λ» + δ) * |(r : ℝ)| := by
        have hh := (le_div_iff_of_neg r.property).mp (show -δ - «λ» ≤ x / (r : ℝ) by linarith only [hcone.1])
        rw [abs_of_neg r.property]
        nlinarith only [hh]
      have hxR : R ≤ x := by
        have hh := (div_le_iff₀ (sub_pos.mpr hδl)).mp hr
        nlinarith only [hh, hxlo]
      have hh := (abs_le.mp (htail x hxR)).1
      have hm := mul_le_mul_of_nonneg_left hxhi hε.le
      have heq : ε * («λ» + δ) = -b := by
        dsimp [ε]
        exact div_mul_cancel₀ _ (ne_of_gt hlp)
      rw [← mul_assoc, heq] at hm
      linarith only [hh, hm]
    have hm := mul_le_mul_of_nonneg_left hlow
      (show (0 : EReal) ≤ ((|(r : ℝ)|⁻¹ : ℝ) : EReal) by
        exact_mod_cast inv_nonneg.mpr hrp.le)
    have heq : |(r : ℝ)|⁻¹ * (b * |(r : ℝ)|) = b := by
      field_simp
    simpa only [← EReal.coe_mul, heq] using hm
  exact (not_le_of_gt hlb) hb

/-- The tail conditions in `specialW` give one cone width and one opposite-tail
slope for W1--W3. -/
theorem positiveSlopeConditions_of_g1
    (g : ℝ → PositiveReal) (hl : locally_bounded_log g) («λ» : ℝ) (h : 0 < «λ») :
    g1 g «λ» → PositiveSlopeConditions g «λ» := by
  rintro ⟨hleft, hright⟩
  -- Choose the opposite-tail slope once, before taking any tolerance.
  obtain ⟨b, hb, hbl⟩ := EReal.lt_iff_exists_real_btwn.mp hleft
  let μ := -b
  have hμ : -μ < «λ» := by
    simpa only [μ, neg_neg] using EReal.coe_lt_coe_iff.mp hbl
  have hμadmissible : -1 < μ / «λ» := by
    apply (lt_div_iff₀ h).mpr
    linarith only [hμ]
  -- Any fixed cone width strictly between zero and the slope works.
  refine ⟨⟨«λ» / 2, by linarith, by linarith,
    cone_lower g «λ» («λ» / 2) (by linarith) (by linarith) hright, ?_⟩,
    μ, hμadmissible, ?_⟩
  · -- The same-sign half-line bound controls every tested exterior.
    intro δ _hδ _hδl
    have hs := normalized_upper g «λ» (Set.Ici 0) (same_sign_upper g hl «λ» hright)
    apply le_trans ?_ hs
    apply limsup_le_limsup (hu := by isBoundedDefault) (hv := by isBoundedDefault)
    filter_upwards [] with r
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun _ => ?_
    have hx0 : 0 ≤ x := (mul_nonneg_iff_of_pos_left h).mp hx
    exact le_iSup_of_le x (le_iSup_of_le hx0 le_rfl)
  · -- Use the chosen slope for the entire opposite half-line.
    have ht : limsup (fun x : NegativeReal =>
        ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity < (-μ : ℝ) := by
      simpa only [μ, neg_neg] using hb
    have hs := normalized_upper g μ (Set.Iic 0) (opposite_sign_upper g hl μ ht)
    apply le_trans ?_ hs
    apply limsup_le_limsup (hu := by isBoundedDefault) (hv := by isBoundedDefault)
    filter_upwards [] with r
    refine iSup_le fun x => iSup_le fun hx => ?_
    have hx0 : x ≤ 0 := by nlinarith only [h, hx]
    exact le_iSup_of_le x (le_iSup_of_le hx0 le_rfl)

end KPZErgodicity.AppendixC
