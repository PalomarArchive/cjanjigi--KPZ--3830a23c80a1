module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.LocallyBoundedLog
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import KPZErgodicity.AppendixC.PositiveMembershipBackward
public import KPZErgodicity.AppendixC.PositiveMembershipForward
public import KPZErgodicity.AppendixC.Reflection
public import KPZErgodicity.AppendixC.ZeroMembership
import Mathlib.Tactic

/-! Stationary initial-data membership, with the Q1/Q7 integrability conditions. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem stationary_local_integrability
    (g : ℝ → PositiveReal) (hg : Measurable g) (hl : locally_bounded_log g) :
    eventually_locally_integrable (stationaryDatum g) := by
  -- Q7 requires eventual local integrability; stationary slices share one proof.
  exact Eventually.of_forall fun _ => locallyIntegrable_of_locally_bounded_log g hg hl

private theorem stationary_zero_core
    (g : ℝ → PositiveReal) (hg : Measurable g) (hl : locally_bounded_log g) :
    w_zero_core (stationaryDatum g) 1 := by
  -- The fixed core mass is finite and strictly positive.
  obtain ⟨hi, hp⟩ := positive_finite_core g hg hl 1 zero_lt_one
  have hm : (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ)) =
      ENNReal.ofReal (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (g x).property.le)).symm
  refine ⟨Eventually.of_forall (fun _ => ⟨hi, ?_⟩), ?_⟩
  · change (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ)) < ⊤
    rw [hm]
    exact ENNReal.ofReal_lt_top
  -- A constant finite logarithm divided by the time magnitude tends to zero.
  have ht : Tendsto (fun r : NegativeReal => |(r : ℝ)|⁻¹ *
      Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ))) negativeInfinity (𝓝 0) := by
    have ha : Tendsto (fun r : NegativeReal => |(r : ℝ)|) negativeInfinity atTop :=
      tendsto_abs_atBot_atTop.comp tendsto_comap
    simpa only [Pi.inv_apply, zero_mul] using ha.inv_tendsto_atTop.mul_const
      (Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)))
  have : NeBot negativeInfinity := by
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atBot : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hx => hx
  have he := (EReal.tendsto_coe.mpr ht)
  have heq : (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ))) =
      (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ *
        Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)) : ℝ) : EReal)) := by
    funext r
    rw [hm, ENNReal.log_ofReal_of_pos hp, EReal.coe_mul]
  change 0 ≤ liminf (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ))) negativeInfinity
  rw [heq, he.liminf_eq]
  rfl

private theorem reflected_positive_membership
    (g : ℝ → PositiveReal) («λ» : ℝ) (hlam : «λ» < 0) :
    PositiveSlopeConditions (fun x => g (-x)) (-«λ») ↔
    ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |«λ»| ∧
      w1 (stationaryDatum g) «λ» δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) «λ» δ) ∧
      ∃ μ : ℝ, -1 < μ / «λ» ∧ w3 (stationaryDatum g) «λ» μ) := by
  -- Reflection preserves the cone width and negates the opposite-tail witness.
  unfold PositiveSlopeConditions
  rw [abs_of_neg hlam]
  have hc : (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < -«λ» ∧
      w1 (stationaryDatum (fun x => g (-x))) (-«λ») δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        w2 (stationaryDatum (fun x => g (-x))) (-«λ») δ) ↔
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < -«λ» ∧
      w1 (stationaryDatum g) «λ» δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) «λ» δ) := by
    simp_rw [(reflection_w g «λ» _ 0).1, (reflection_w g «λ» _ 0).2.1]
  rw [hc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨μ, ha, hw⟩
    refine ⟨-μ, ?_, ?_⟩
    · simpa only [div_neg, neg_div] using ha
    · have hh := (reflection_w g «λ» 0 (-μ)).2.2
      simpa only [neg_neg] using hh.mp (by simpa only [neg_neg] using hw)
  · rintro ⟨μ, ha, hw⟩
    refine ⟨-μ, ?_, (reflection_w g «λ» 0 μ).2.2.mpr hw⟩
    simpa only [neg_div_neg_eq] using ha

/-- In `specialW`, stationary positive data with locally bounded logarithm belong
to the initial-data class (with Q1/Q7) exactly when the slope's tail conditions hold. -/
theorem stationary_datum_mem_initial_data_class_iff_provider
    («λ» : ℝ) (g : ℝ → PositiveReal)
    (hg : Measurable g) (hlog : locally_bounded_log g) :
    stationaryDatum g ∈ initialDataClass «λ» ↔
      (0 < «λ» → g1 g «λ») ∧ («λ» < 0 → g2 g «λ») ∧ («λ» = 0 → g3 g) := by
  have hlocal := stationary_local_integrability g hg hlog
  have hcore := stationary_zero_core g hg hlog
  have hlr : locally_bounded_log (fun x => g (-x)) := by
    intro K hK
    obtain ⟨M, hM⟩ := hlog ((fun x : ℝ => -x) '' K) (hK.image continuous_neg)
    exact ⟨M, fun x hx => hM (-x) ⟨x, hx, rfl⟩⟩
  -- At positive slope, the ray conditions give exactly the shared class witnesses.
  have hpos (hp : 0 < «λ») :
      ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |«λ»| ∧
        w1 (stationaryDatum g) «λ» δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) «λ» δ) ∧
        ∃ μ : ℝ, -1 < μ / «λ» ∧ w3 (stationaryDatum g) «λ» μ) ↔ g1 g «λ» := by
    rw [abs_of_pos hp]
    exact ⟨g1_of_positiveSlopeConditions g «λ» hp,
      positiveSlopeConditions_of_g1 g hlog «λ» hp⟩
  -- Negative slope is the positive result after reflection.
  have hneg (hn : «λ» < 0) :
      ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |«λ»| ∧
        w1 (stationaryDatum g) «λ» δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) «λ» δ) ∧
        ∃ μ : ℝ, -1 < μ / «λ» ∧ w3 (stationaryDatum g) «λ» μ) ↔ g2 g «λ» := by
    rw [← reflected_positive_membership g «λ» hn,
      ← g1_reflection_iff_g2 g «λ» hn]
    exact ⟨g1_of_positiveSlopeConditions _ (-«λ») (neg_pos.mpr hn),
      positiveSlopeConditions_of_g1 _ hlr (-«λ») (neg_pos.mpr hn)⟩
  -- At zero slope the tail equivalence combines with one fixed positive core.
  have hzero :
      (∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          w_zero_tail (stationaryDatum g) δ ∧ w_zero_core (stationaryDatum g) c) ↔
      g3 g := by
    constructor
    · rintro ⟨δ₀, c, hδ₀, _, hw⟩
      exact (zero_tail_iff g).mp ⟨δ₀, hδ₀, fun δ hd he => (hw δ hd he).1⟩
    · intro hz
      obtain ⟨δ₀, hδ₀, hw⟩ := (zero_tail_iff g).mpr hz
      exact ⟨δ₀, 1, hδ₀, zero_lt_one, fun δ hd he => ⟨hw δ hd he, hcore⟩⟩
  change ((∀ r : NonpositiveTime, Measurable (stationaryDatum g r)) ∧
    eventually_locally_integrable (stationaryDatum g) ∧ _) ↔ _
  constructor
  · rintro ⟨_, _, hn, hz⟩
    exact ⟨fun hp => (hpos hp).mp (hn (ne_of_gt hp)),
      fun hm => (hneg hm).mp (hn (ne_of_lt hm)), fun he => hzero.mp (hz he)⟩
  · rintro ⟨hp, hn, hz⟩
    refine ⟨fun _ => hg, hlocal, ?_, fun he => hzero.mpr (hz he)⟩
    intro he
    rcases lt_or_gt_of_ne he with hm | hm
    · exact (hneg hm).mpr (hn hm)
    · exact (hpos hm).mpr (hp hm)

end KPZErgodicity.AppendixC

end
