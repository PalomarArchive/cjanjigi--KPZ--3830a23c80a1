module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Topology.ContinuousMap.Basic
import GreensCDRP.Chaos.Positivity.CompactInverse
import GreensCDRP.Continuity.OrderedBoxCharts
import GreensCDRP.Continuity.TrimmedKolmogorov
import GreensCDRP.Continuity.KCSets
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Continuous reciprocal modifications

On each box, a continuous modification agrees almost surely with the reciprocal of the supplied
field at each chart dyadic, supporting positivity in `prop:rncont`.
-/

open MeasureTheory

public section

namespace GreensCDRP

universe u

/-- Per-box continuous reciprocal modifications of this same supplied field, at chart dyadics.
Source: `prop:rncont`. -/
theorem isRnField_exists_box_reciprocal :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z → ∀ n : ℕ,
    ∃ Φ : C(↥(kolmogorovChentsovIndexSet 3 0), ↥timeOrderedQuadruples × ℝ),
      (∀ r,
        (Φ r).1.1 =
          (-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 0,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4,
            -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 1) ∧
          (Φ r).2 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 2) ∧
      ∃ H : Ω → C(↥(kolmogorovChentsovIndexSet 3 0), ℝ),
        (∀ r, Measurable (fun ω => H ω r)) ∧
        ∀ r : ↥(kolmogorovChentsovIndexSet 3 0), r.1 ∈ kolmogorovChentsovDyadicSet 3 0 →
          (fun ω => H ω r) =ᵐ[P] fun ω => (Z ω (Φ r))⁻¹ := by
  intro Ω _ P W hW Z hZ n
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  obtain ⟨e, he, -⟩ := exists_ordered_box_kc_homeomorph n
  refine ⟨⟨fun r => (e r).1, continuous_subtype_val.comp e.continuous⟩, fun r => he r, ?_⟩
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨C, hC, hI3⟩ := isRnField_compact_inverse_moment_le.{u} 84 (2 ^ n) (2 ^ n) (2 ^ n)
    (by norm_num) hR1 hR1 hR1
  -- the chart enlarges each unit increment by at most the factor (2·2ⁿ)^84
  have hstep : ∀ δ q : ℝ, |δ| ≤ 1 → 6 ≤ q → q ≤ 84 →
      |2 * (2 : ℝ) ^ n * δ| ^ q ≤ (2 * (2 : ℝ) ^ n) ^ (84 : ℝ) * |δ| ^ (6 : ℝ) := by
    intro δ q hδ h6 h84
    have hc : (1 : ℝ) ≤ 2 * 2 ^ n := by linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ n),
      Real.mul_rpow (by positivity) (abs_nonneg _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hc h84)
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hδ (by norm_num) h6)
      (by positivity) (by positivity)
  have hdiff : ∀ u v : ↥(kolmogorovChentsovIndexSet 3 0),
      ∫⁻ ω, ENNReal.ofReal (dist ((Z ω (e u).1)⁻¹) ((Z ω (e v).1)⁻¹) ^ (84 : ℝ)) ∂P ≤
        ENNReal.ofReal (C * (2 * (2 : ℝ) ^ n) ^ (84 : ℝ) *
          ∑ i, |u.1 i - v.1 i| ^ (((3 + 2 : ℕ) : ℝ) + 1)) := by
    intro u v
    obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := (e u).2
    obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := (e v).2
    have h : ∫⁻ ω, ENNReal.ofReal |(Z ω (e u).1)⁻¹ - (Z ω (e v).1)⁻¹| ^ (84 : ℝ) ∂P ≤
        ENNReal.ofReal (C *
          (|(e u).1.1.1.1 - (e v).1.1.1.1| ^ ((84 : ℝ) / 14) +
            |(e u).1.1.1.2.2.1 - (e v).1.1.1.2.2.1| ^ ((84 : ℝ) / 14) +
            |(e u).1.1.1.2.1 - (e v).1.1.1.2.1| ^ ((84 : ℝ) / 2) +
            |(e u).1.1.1.2.2.2 - (e v).1.1.1.2.2.2| ^ ((84 : ℝ) / 2) +
            |(e u).1.2 - (e v).1.2| ^ (84 : ℝ))) :=
      hI3 Ω P W hW Z hZ (e u).1.1.1.1 (e u).1.1.1.2.1 (e u).1.1.1.2.2.1 (e u).1.1.1.2.2.2
        (e u).1.2 (e v).1.1.1.1 (e v).1.1.1.2.1 (e v).1.1.1.2.2.1 (e v).1.1.1.2.2.2 (e v).1.2
        (e u).1.1.2 (e v).1.1.2 hu1 hu3 hv1 hv3 hu2 hu4 hv2 hv4 hu5 hv5
    have hu := (he u).1
    have hv := (he v).1
    have hub := (he u).2
    have hvb := (he v).2
    have ds : (e u).1.1.1.1 - (e v).1.1.1.1 = 2 * 2 ^ n * (u.1 3 - v.1 3) := by
      rw [congrArg Prod.fst hu, congrArg Prod.fst hv]
      ring
    have dy : (e u).1.1.1.2.1 - (e v).1.1.1.2.1 = 2 * 2 ^ n * (u.1 0 - v.1 0) := by
      rw [congrArg (fun q => q.2.1) hu, congrArg (fun q => q.2.1) hv]
      ring
    have dt : (e u).1.1.1.2.2.1 - (e v).1.1.1.2.2.1 = 2 * 2 ^ n * (u.1 4 - v.1 4) := by
      rw [congrArg (fun q => q.2.2.1) hu, congrArg (fun q => q.2.2.1) hv]
      ring
    have dx : (e u).1.1.1.2.2.2 - (e v).1.1.1.2.2.2 = 2 * 2 ^ n * (u.1 1 - v.1 1) := by
      rw [congrArg (fun q => q.2.2.2) hu, congrArg (fun q => q.2.2.2) hv]
      ring
    have db : (e u).1.2 - (e v).1.2 = 2 * 2 ^ n * (u.1 2 - v.1 2) := by
      rw [hub, hvb]
      ring
    rw [ds, dy, dt, dx, db] at h
    have hone : ∀ i, |u.1 i - v.1 i| ≤ 1 := abs_sub_le_one_of_mem_kcIndexSet u.2 v.2
    have k3 := hstep _ ((84 : ℝ) / 14) (hone 3) (by norm_num) (by norm_num)
    have k4 := hstep _ ((84 : ℝ) / 14) (hone 4) (by norm_num) (by norm_num)
    have k0 := hstep _ ((84 : ℝ) / 2) (hone 0) (by norm_num) (by norm_num)
    have k1 := hstep _ ((84 : ℝ) / 2) (hone 1) (by norm_num) (by norm_num)
    have k2 := hstep _ (84 : ℝ) (hone 2) (by norm_num) le_rfl
    have e6 : (((3 + 2 : ℕ) : ℝ) + 1) = 6 := by norm_num
    calc ∫⁻ ω, ENNReal.ofReal (dist ((Z ω (e u).1)⁻¹) ((Z ω (e v).1)⁻¹) ^ (84 : ℝ)) ∂P
        = ∫⁻ ω, ENNReal.ofReal |(Z ω (e u).1)⁻¹ - (Z ω (e v).1)⁻¹| ^ (84 : ℝ) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      _ ≤ _ := h
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [e6, Fin.sum_univ_five, mul_assoc C]
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          rw [mul_add, mul_add, mul_add, mul_add]
          linarith
  let X : ↥(kolmogorovChentsovDyadicSet 3 0) → Ω → ℝ := fun r ω =>
    (Z ω (e ⟨r.1, kcDyadicSet_subset_kcIndexSet 3 0 r.2⟩).1)⁻¹
  have hXm : ∀ r, Measurable (X r) := fun r =>
    ((ContinuousMap.measurable_eval _).comp hZ.1).inv
  obtain ⟨Y, hYc, hYm, hYd⟩ := exists_continuous_measurable_kc_trimmed P le_rfl 3 0
    ⟨le_rfl, by norm_num⟩ X hXm (C * (2 * (2 : ℝ) ^ n) ^ (84 : ℝ)) 1 84 (by positivity)
    one_pos (by norm_num) (fun r s => hdiff _ _)
  exact ⟨fun ω => ⟨fun s => Y s ω, hYc ω⟩, fun r => hYm r, fun r hr => hYd r hr⟩

end GreensCDRP

end
