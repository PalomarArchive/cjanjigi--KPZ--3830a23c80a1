module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Deterministic eventual envelopes supplied by the conditions in `def:initF`.

Source: KM-E12/KM-E13, using Appendix C `W1`, `W2`, `W3`, `W''` and `def:initF`.
-/

namespace KPZFormalization

open Filter MeasureTheory Set
open KPZErgodicity.AppendixC

/-- `W1` yields the lower envelope throughout the closed cone.
Source: Appendix C, `W1`. -/
private theorem w1_line_envelope (f : InitialDatum) (lam δ η : ℝ) (hη : 0 < η)
    (hw : w1 f lam δ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      |x / (r : ℝ) + lam| ≤ δ →
      lam * x - η * |(r : ℝ)| ≤ Real.log (f ⟨r, r.property.le⟩ x : ℝ) := by
  -- Extract the strict lower limit and specialize the cone infimum.
  have he := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (show ((-η : ℝ) : EReal) < 0 by exact_mod_cast neg_neg_of_pos hη) hw)
  filter_upwards [he] with r hr x hx
  have hi : (⨅ (y : ℝ) (_ : |y / (r : ℝ) + lam| ≤ δ),
      ((Real.log (f ⟨r, r.property.le⟩ y : ℝ) - lam * y : ℝ) : EReal)) ≤
      ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x : ℝ) : EReal) :=
    iInf_le_of_le x (iInf_le_of_le hx le_rfl)
  have hm := mul_le_mul_of_nonneg_left hi
    (show (0 : EReal) ≤ ((|(r : ℝ)|⁻¹ : ℝ) : EReal) by
      exact_mod_cast inv_nonneg.mpr (abs_nonneg (r : ℝ)))
  have hh : -η < |(r : ℝ)|⁻¹ *
      (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) := by
    exact EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_mul] using hr.trans_le hm)
  -- Clear the positive normalization to obtain the lower envelope.
  have hp : 0 < |(r : ℝ)| := abs_pos.mpr (ne_of_lt r.property)
  have hv : -η <
      (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) / |(r : ℝ)| := by
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hm' := mul_lt_mul_of_pos_right hv hp
  have hm'' : -η * |(r : ℝ)| <
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x := by
    convert hm' using 1
    field_simp
  nlinarith

/-- `W2` yields the same-sign exterior upper envelope.
Source: Appendix C, `W2`. -/
private theorem w2_line_envelope (f : InitialDatum) (lam δ η : ℝ) (hη : 0 < η)
    (hw : w2 f lam δ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      0 ≤ lam * x → δ ≤ |x / (r : ℝ) + lam| →
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤ lam * x + η * (|(r : ℝ)| + |x|) := by
  -- Extract the strict upper limit and specialize the relevant supremum.
  have he := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hw (show (0 : EReal) < (η : EReal) by exact_mod_cast hη))
  filter_upwards [he] with r hr x hx hδ
  have hh : (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) /
      (|(r : ℝ)| + |x|) < η := by
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (by
      exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hδ le_rfl))) hr)
  -- Clear the positive normalization.
  have hd : 0 < |(r : ℝ)| + |x| := add_pos_of_pos_of_nonneg
    (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x)
  have hm := (div_lt_iff₀ hd).mp hh
  linarith

/-- `W3` retains its class witness `μ` on the opposite-sign half line.
Source: Appendix C, `W3`. -/
private theorem w3_line_envelope (f : InitialDatum) (lam μ η : ℝ) (hη : 0 < η)
    (hw : w3 f lam μ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      lam * x ≤ 0 →
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤ μ * x + η * (|(r : ℝ)| + |x|) := by
  -- Extract the eventual bound from the limsup inequality.
  have he := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hw (show (0 : EReal) < (η : EReal) by exact_mod_cast hη))
  filter_upwards [he] with r hr x hx
  -- Specialize the supremum to this source coordinate and half-line point.
  have hh : (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - μ * x) /
      (|(r : ℝ)| + |x|) < η := by
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (by
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)) hr)
  -- Clear the positive normalization to recover the unnormalized estimate.
  have hd : 0 < |(r : ℝ)| + |x| := add_pos_of_pos_of_nonneg
    (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x)
  have hm := (div_lt_iff₀ hd).mp hh
  linarith

/-- `WZeroTail` gives the zero-slope exterior envelope.
Source: Appendix C, `W''` exterior condition. -/
private theorem wzero_tail_line_envelope (f : InitialDatum) (δ η : ℝ) (hη : 0 < η)
    (hw : w_zero_tail f δ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      δ * |(r : ℝ)| ≤ |x| →
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤ η * (|(r : ℝ)| + |x|) := by
  -- Extract the eventual bound from the limsup inequality.
  have he := eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hw (show (0 : EReal) < (η : EReal) by exact_mod_cast hη))
  filter_upwards [he] with r hr x hx
  -- Specialize the supremum to this source coordinate and tail point.
  have hh : Real.log (f ⟨r, r.property.le⟩ x : ℝ) /
      (|(r : ℝ)| + |x|) < η := by
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (by
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)) hr)
  -- Clear the positive normalization to recover the unnormalized estimate.
  have hd : 0 < |(r : ℝ)| + |x| := add_pos_of_pos_of_nonneg
    (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x)
  exact (div_lt_iff₀ hd).mp hh |>.le

/-- The core clause of `W''` gives a positive finite real core mass and its
eventual logarithmic lower estimate. Source: Appendix C, `W''` core clause. -/
private theorem wzero_core_line_envelope (f : InitialDatum) (c η : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hw : w_zero_core f c) :
    ∀ᶠ r : NegativeReal in negativeInfinity,
      IntegrableOn (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) (Icc (-c) c) volume ∧
      0 < ∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ) ∧
      Real.exp (-η * |(r : ℝ)|) ≤
        ∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ) := by
  -- Extract the eventual normalized lower bound from the liminf inequality.
  have he := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le
      (show ((-η : ℝ) : EReal) < 0 by exact_mod_cast neg_neg_of_pos hη) hw.2)
  -- Intersect the lower bound with the supplied core integrability event.
  filter_upwards [hw.1, he] with r ⟨hi, _⟩ hr
  -- Strict positivity follows from pointwise positivity on an interval of positive length.
  have hpos : 0 < ∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (f ⟨r, r.property.le⟩ x).property.le) hi).2
    have hs : Function.support (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact ne_of_gt (f ⟨r, r.property.le⟩ x).property
    rw [hs, univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  -- Integrability identifies the restricted lintegral with the real integral.
  have hmass : (∫⁻ x in Icc (-c) c,
      ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ)) =
      ENNReal.ofReal (∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ)) := by
    symm
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => (f ⟨r, r.property.le⟩ x).property.le)
  -- Convert the normalized extended-log lower bound into a real-log estimate.
  have hlog := hr
  rw [hmass, ENNReal.log_ofReal_of_pos hpos] at hlog
  -- Exponentiation yields the asserted finite-mass lower bound.
  have habs : 0 < |(r : ℝ)| := abs_pos.mpr (ne_of_lt r.property)
  have hdiv : -η < Real.log (∫ x in Icc (-c) c,
      (f ⟨r, r.property.le⟩ x : ℝ)) / |(r : ℝ)| := by
    exact EReal.coe_lt_coe_iff.mp (by
      simpa only [EReal.coe_mul, div_eq_mul_inv, mul_comm] using hlog)
  have hlog' : -η * |(r : ℝ)| <
      Real.log (∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ)) :=
    by
      have hm := mul_lt_mul_of_pos_right hdiv habs
      calc
        -η * |(r : ℝ)| <
            (Real.log (∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ)) /
              |(r : ℝ)|) * |(r : ℝ)| := hm
        _ = Real.log (∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ)) := by
          field_simp
  refine ⟨hi, hpos, ?_⟩
  have hexp := Real.exp_le_exp.mpr hlog'.le
  rw [Real.exp_log hpos] at hexp
  exact hexp

/-- The nonzero-slope envelopes, with the witnesses of `initialDataClass`.
Source: Appendix C, `def:initF`, `W1`, `W2`, and `W3`. -/
theorem initial_data_class_nonzero_line_envelopes (f : InitialDatum) (lam : ℝ)
    (hf : f ∈ initialDataClass lam) (hlam : lam ≠ 0) :
    ∃ δ₀ μ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧ -1 < μ / lam ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ η : ℝ, 0 < η →
        ∀ᶠ r : NegativeReal in negativeInfinity,
          LocallyIntegrable (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) volume ∧
          (∀ x : ℝ, |x / (r : ℝ) + lam| ≤ δ →
            lam * x - η * |(r : ℝ)| ≤ Real.log (f ⟨r, r.property.le⟩ x : ℝ)) ∧
          (∀ x : ℝ, 0 ≤ lam * x → δ ≤ |x / (r : ℝ) + lam| →
            Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤
              lam * x + η * (|(r : ℝ)| + |x|)) ∧
          (∀ x : ℝ, lam * x ≤ 0 →
            Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤
              μ * x + η * (|(r : ℝ)| + |x|)) := by
  -- Retain both witnesses and their literal inequalities from the class.
  obtain ⟨⟨δ₀, hδ₀, hδlam, hw1, hw2⟩, μ, hμ, hw3⟩ := hf.2.2.1 hlam
  refine ⟨δ₀, μ, hδ₀, hδlam, hμ, ?_⟩
  intro δ hδ hδle η hη
  -- Intersect the three envelopes with eventual local integrability.
  filter_upwards [hf.2.1, w1_line_envelope f lam δ₀ η hη hw1,
    w2_line_envelope f lam δ η hη (hw2 δ hδ hδle),
    w3_line_envelope f lam μ η hη hw3] with r hi hcore hsame hopp
  refine ⟨hi, ?_, hsame, hopp⟩
  intro x hx
  exact hcore x (hx.trans hδle)

/-- The zero-slope tail and core envelopes, with the witnesses of
`initialDataClass`. Source: Appendix C, `def:initF` and `W''`. -/
theorem initial_data_class_zero_line_envelopes (f : InitialDatum) (lam : ℝ)
    (hf : f ∈ initialDataClass lam) (hlam : lam = 0) :
    ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ η : ℝ, 0 < η →
        ∀ᶠ r : NegativeReal in negativeInfinity,
          LocallyIntegrable (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) volume ∧
          (∀ x : ℝ, δ * |(r : ℝ)| ≤ |x| →
            Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤ η * (|(r : ℝ)| + |x|)) ∧
          IntegrableOn (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) (Icc (-c) c) volume ∧
          0 < ∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ) ∧
          Real.exp (-η * |(r : ℝ)|) ≤
            ∫ x in Icc (-c) c, (f ⟨r, r.property.le⟩ x : ℝ) := by
  -- Retain the common exterior width and core radius from the class.
  obtain ⟨δ₀, c, hδ₀, hc, hw⟩ := hf.2.2.2 hlam
  refine ⟨δ₀, c, hδ₀, hc, ?_⟩
  intro δ hδ hδle η hη
  obtain ⟨htail, hcore⟩ := hw δ hδ hδle
  -- Intersect the tail and core estimates with local integrability.
  filter_upwards [hf.2.1, wzero_tail_line_envelope f δ η hη htail,
    wzero_core_line_envelope f c η hc hη hcore] with r hi ht hc'
  exact ⟨hi, ht, hc'⟩

end KPZFormalization
