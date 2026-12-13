module

public import KPZErgodicity.Frozen.AppendixC.InitialData.W1
public import KPZErgodicity.Frozen.AppendixC.InitialData.W2
public import KPZErgodicity.Frozen.AppendixC.InitialData.W3
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Field

/-! Positive-ray and opposite-tail consequences of the stationary cone conditions. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter
open scoped Topology

/-- The shared cone and opposite-tail witnesses used in `specialW` at positive slope. -/
def PositiveSlopeConditions (g : ℝ → PositiveReal) («λ» : ℝ) : Prop :=
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < «λ» ∧
    w1 (stationaryDatum g) «λ» δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) «λ» δ) ∧
  ∃ μ : ℝ, -1 < μ / «λ» ∧ w3 (stationaryDatum g) «λ» μ

private theorem w1_pointwise
    (g : ℝ → PositiveReal) («λ» δ ε : ℝ) (hε : 0 < ε)
    (hw : w1 (stationaryDatum g) «λ» δ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      |x / (r : ℝ) + «λ»| ≤ δ →
      -ε * |(r : ℝ)| < Real.log (g x : ℝ) - «λ» * x := by
  have he := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (show ((-ε : ℝ) : EReal) < 0 by exact_mod_cast neg_neg_of_pos hε) hw)
  filter_upwards [he] with r hr x hx
  have hi : (⨅ (y : ℝ) (_ : |y / (r : ℝ) + «λ»| ≤ δ),
      ((Real.log (g y : ℝ) - «λ» * y : ℝ) : EReal)) ≤
      ((Real.log (g x : ℝ) - «λ» * x : ℝ) : EReal) :=
    iInf_le_of_le x (iInf_le_of_le hx le_rfl)
  have hm := mul_le_mul_of_nonneg_left hi
    (show (0 : EReal) ≤ ((|(r : ℝ)|⁻¹ : ℝ) : EReal) by
      exact_mod_cast inv_nonneg.mpr (abs_nonneg (r : ℝ)))
  have hh : -ε < |(r : ℝ)|⁻¹ * (Real.log (g x : ℝ) - «λ» * x) := by
    exact EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_mul] using hr.trans_le hm)
  have hp : 0 < |(r : ℝ)| := abs_pos.mpr (ne_of_lt r.property)
  have := (lt_div_iff₀ hp).mp (show -ε <
      (Real.log (g x : ℝ) - «λ» * x) / |(r : ℝ)| by
        simpa only [div_eq_mul_inv, mul_comm] using hh)
  exact this

private theorem w2_pointwise
    (g : ℝ → PositiveReal) («λ» δ ε : ℝ) (hε : 0 < ε)
    (hw : w2 (stationaryDatum g) «λ» δ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      0 ≤ «λ» * x → δ ≤ |x / (r : ℝ) + «λ»| →
      Real.log (g x : ℝ) - «λ» * x < ε * (|(r : ℝ)| + |x|) := by
  simp only [w2, stationaryDatum] at hw
  have he := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hw (show (0 : EReal) < (ε : EReal) by exact_mod_cast hε))
  filter_upwards [he] with r hr x hx hδ
  have hh : (Real.log (g x : ℝ) - «λ» * x) / (|(r : ℝ)| + |x|) < ε :=
    EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt
      (by
        refine le_iSup_of_le x ?_
        refine le_iSup_of_le hx ?_
        exact le_iSup_of_le hδ le_rfl) hr)
  exact (div_lt_iff₀ (add_pos_of_pos_of_nonneg
    (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x))).mp hh

private theorem w3_pointwise
    (g : ℝ → PositiveReal) («λ» μ ε : ℝ) (hε : 0 < ε)
    (hw : w3 (stationaryDatum g) «λ» μ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      «λ» * x ≤ 0 →
      Real.log (g x : ℝ) - μ * x < ε * (|(r : ℝ)| + |x|) := by
  have he := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hw (show (0 : EReal) < (ε : EReal) by exact_mod_cast hε))
  filter_upwards [he] with r hr x hx
  have hh : (Real.log (g x : ℝ) - μ * x) / (|(r : ℝ)| + |x|) < ε :=
    EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (by
      refine le_iSup_of_le x ?_
      exact le_iSup_of_le hx le_rfl) hr)
  exact (div_lt_iff₀ (add_pos_of_pos_of_nonneg
    (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x))).mp hh

private theorem positive_tail_bound
    (g : ℝ → PositiveReal) («λ» δ : ℝ) (h : 0 < «λ») (hδ : 0 < δ)
    (hw1 : w1 (stationaryDatum g) «λ» δ)
    (hw2 : w2 (stationaryDatum g) «λ» δ) :
    Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 «λ») := by
  let c := «λ» + δ
  have hc : 0 < c := add_pos h hδ
  let ρ : PositiveReal → NegativeReal := fun x =>
    ⟨-(x : ℝ) / c, div_neg_of_neg_of_pos (neg_neg_of_pos x.property) hc⟩
  have hρ : Tendsto ρ positiveInfinity negativeInfinity := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_div_const_atBot_of_pos hc).mpr
      (tendsto_neg_atTop_atBot.comp tendsto_comap)
  have estimates (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ x : PositiveReal in positiveInfinity,
        «λ» - ε < Real.log (g x : ℝ) / (x : ℝ) ∧
        Real.log (g x : ℝ) / (x : ℝ) < «λ» + ε := by
    let η := ε * c / (2 * (1 + c))
    have hη : 0 < η := div_pos (mul_pos hε hc) (by linarith)
    have hlow := hρ.eventually (w1_pointwise g «λ» δ η hη hw1)
    have hupp := hρ.eventually (w2_pointwise g «λ» δ η hη hw2)
    -- The inverse ray runs over the common boundary of the cone and exterior.
    filter_upwards [hlow, hupp] with x hl hu
    have hr : (ρ x : ℝ) = -(x : ℝ) / c := rfl
    have habs : |(ρ x : ℝ)| = (x : ℝ) / c := by
      rw [abs_of_neg (ρ x).property, hr, neg_div, neg_neg]
    have hboundary : |(x : ℝ) / (ρ x : ℝ) + «λ»| = δ := by
      rw [hr]
      have heq : (x : ℝ) / (-(x : ℝ) / c) + «λ» = -δ := by
        have heq0 : (x : ℝ) / (-(x : ℝ) / c) = -c := by
          field_simp [ne_of_gt x.property, ne_of_gt hc]
        rw [heq0]
        dsimp [c]
        ring
      rw [heq, abs_neg, abs_of_pos hδ]
    have hl' := hl (x : ℝ) hboundary.le
    have hu' := hu (x : ℝ) (mul_nonneg h.le x.property.le) hboundary.ge
    rw [habs] at hl' hu'
    rw [abs_of_pos x.property] at hu'
    have hηc : η * (1 + c) = ε * c / 2 := by
      dsimp [η]
      field_simp
    have hηlt : η < ε * c := by
      have : 0 < η * c := mul_pos hη hc
      nlinarith
    have hηupper : η * (1 / c + 1) < ε := by
      apply (mul_lt_mul_iff_left₀ hc).mp
      have heq : (η * (1 / c + 1)) * c = η * (1 + c) := by
        field_simp
      rw [heq, hηc]
      nlinarith
    constructor
    · apply (lt_div_iff₀ x.property).mpr
      have := mul_lt_mul_of_pos_right hηlt (div_pos x.property hc)
      have heq : (ε * c) * ((x : ℝ) / c) = ε * (x : ℝ) := by
        field_simp
      rw [heq] at this
      nlinarith
    · apply (div_lt_iff₀ x.property).mpr
      have hh := mul_lt_mul_of_pos_right hηupper x.property
      have heq : η * (1 / c + 1) * (x : ℝ) = η * ((x : ℝ) / c + (x : ℝ)) := by ring
      rw [heq] at hh
      linarith
  -- Convert the estimates for every tolerance into the full real-ray limit.
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact (estimates («λ» - b) (sub_pos.mpr hb)).mono fun x hx => by
      convert hx.1 using 1; ring
  · intro b hb
    exact (estimates (b - «λ») (sub_pos.mpr hb)).mono fun x hx => by
      convert hx.2 using 1; ring

private theorem negative_tail_bound
    (g : ℝ → PositiveReal) («λ» μ : ℝ) (h : 0 < «λ»)
    (hw : w3 (stationaryDatum g) «λ» μ) :
    limsup (fun x : NegativeReal =>
      ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity ≤ (-μ : ℝ) := by
  -- Test W3 at x = r, with the same witness for every tolerance.
  by_contra hn
  obtain ⟨b, hb, hbl⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
  have hab : -μ < b := EReal.coe_lt_coe_iff.mp hb
  have he : 0 < (b + μ) / 4 := by linarith
  have hp := w3_pointwise g «λ» μ ((b + μ) / 4) he hw
  have hev : ∀ᶠ r : NegativeReal in negativeInfinity,
      ((Real.log (g r : ℝ) / |(r : ℝ)| : ℝ) : EReal) ≤ (b : EReal) := by
    filter_upwards [hp] with r hr
    have hh := hr (r : ℝ) (mul_nonpos_of_nonneg_of_nonpos h.le r.property.le)
    have ha : |(r : ℝ)| = -(r : ℝ) := abs_of_neg r.property
    have hh' : Real.log (g r : ℝ) < b * |(r : ℝ)| := by
      rw [ha] at hh ⊢
      have hprod := mul_neg_of_pos_of_neg (show 0 < b + μ by linarith) r.property
      nlinarith only [hh, hprod]
    exact EReal.coe_le_coe (le_of_lt ((div_lt_iff₀
      (abs_pos.mpr (ne_of_lt r.property))).mpr hh'))
  exact (not_le_of_gt hbl) (limsup_le_of_le (by isBoundedDefault) hev)

/-- The cone boundary gives the positive-ray limit and the opposite-tail test
gives the remaining `g1` bound in `specialW`. -/
theorem g1_of_positiveSlopeConditions
    (g : ℝ → PositiveReal) («λ» : ℝ) (h : 0 < «λ») :
    PositiveSlopeConditions g «λ» → g1 g «λ» := by
  rintro ⟨⟨δ, hδ, _, hw1, hw2⟩, μ, ha, hw3⟩
  -- First test the shared cone boundary to obtain the positive-ray limit.
  have hright := positive_tail_bound g «λ» δ h hδ hw1 (hw2 δ hδ le_rfl)
  -- Then test the opposite ray with the fixed tail slope.
  have htail := negative_tail_bound g «λ» μ h hw3
  have hμ : -μ < «λ» := by
    have := (lt_div_iff₀ h).mp ha
    linarith
  -- Assemble the bounds in the defining order of g1.
  exact ⟨htail.trans_lt (EReal.coe_lt_coe hμ), hright⟩

end KPZErgodicity.AppendixC
