module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovIndexSet
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
import GreensCDRP.Continuity.KCSets
import Mathlib.Tactic

/-! # Affine CDRP charts

The charts in `eq:fcases` have separate time, space and temperature scales.
The gap is normalized by `2T`; fixed-temperature charts have dimension four.
-/

@[expose] public section
namespace GreensCDRP

/-- An affine chart scale factors out of an absolute real power (`eq:fcases`). -/
lemma chart_abs_scale_rpow {c a e : ℝ} (hc : 0 ≤ c) :
    |c * a| ^ e = c ^ e * |a| ^ e := by
  rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg a)]

/-- A scale at least one enlarges a nonnegative Hölder power (`eq:fcases`). -/
lemma chart_le_abs_scale_rpow {c a e : ℝ} (hc : 1 ≤ c) (he : 0 ≤ e) :
    |a| ^ e ≤ |c * a| ^ e := by
  rw [chart_abs_scale_rpow (by linarith)]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg a) e) (Real.one_le_rpow hc he)

/-- At distinct chart points the Hölder denominator is positive (`prop:rncont`). -/
lemma kc_chart_den_pos {m : ℕ} {δ : ℝ} (σ : Fin (m + 2) → ℝ)
    {r s : ↥(kolmogorovChentsovIndexSet m δ)} (hrs : r ≠ s) : 0 < ∑ i, |s.1 i - r.1 i| ^ σ i := by
  have hne : s.1 ≠ r.1 := fun he => hrs (Subtype.ext he.symm)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)).mpr
  exact ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _⟩

private theorem scaled_mem_Icc (R : ℝ) (hR : 0 < R) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -R + 2 * R * x ∈ Set.Icc (-R) R := by
  constructor <;> nlinarith [hx.1, hx.2]

private theorem unscaled_mem_Icc (R : ℝ) (hR : 0 < R) (x : ℝ)
    (hx : x ∈ Set.Icc (-R) R) :
    (x + R) / (2 * R) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (by linarith [hx.1]) (by positivity)
  · rw [div_le_one (by positivity)]
    linarith [hx.2]

/-- The five-coordinate affine chart of `eq:fcases` identifies the unit ordered domain
with the time-space box and temperature interval (`prop:rncont`). -/
theorem exists_timeSpaceBox_kc_homeomorph :
    ∀ T K B : ℝ, 0 < T → 0 < K → 0 < B →
      ∃ e : ↥(kolmogorovChentsovIndexSet 3 0) ≃ₜ
          ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        ∀ r, (e r).1.1 = (-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 4, -K + 2 * K * r.1 1) ∧
          (e r).1.2 = -B + 2 * B * r.1 2 := by
  intro T K B  hT hK hB
  have hI : ∀ r : ↥(kolmogorovChentsovIndexSet 3 0), ∀ i, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => mem_Icc_of_mem_kcIndexSet r.2 i
  have htime : ∀ r : ↥(kolmogorovChentsovIndexSet 3 0),
      r.1 3 ≤ r.1 4 := by
    intro r
    have h := r.2.2.2.2.1
    change r.1 3 + 0 ≤ r.1 4 at h
    simpa only [add_zero] using h
  -- Map unit coordinates to the time-space box.
  let F : ↥(kolmogorovChentsovIndexSet 3 0) → ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) := fun r =>
    ⟨((-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
          -T + 2 * T * r.1 4, -K + 2 * K * r.1 1), -B + 2 * B * r.1 2), by
      refine ⟨?_, scaled_mem_Icc B hB _ (hI r 2)⟩
      refine ⟨?_, scaled_mem_Icc T hT _ (hI r 3),
        scaled_mem_Icc T hT _ (hI r 4), scaled_mem_Icc K hK _ (hI r 0),
        scaled_mem_Icc K hK _ (hI r 1)⟩
      change -T + 2 * T * r.1 3 ≤ -T + 2 * T * r.1 4
      nlinarith [htime r]⟩
  -- Normalize the box coordinates, including its time gap.
  let G : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) → ↥(kolmogorovChentsovIndexSet 3 0) := fun q =>
    ⟨![( q.1.1.2.1 + K) / (2 * K), (q.1.1.2.2.2 + K) / (2 * K),
        (q.1.2 + B) / (2 * B), (q.1.1.1 + T) / (2 * T),
        (q.1.1.2.2.1 + T) / (2 * T)], by
      refine ⟨fun i => ?_, (unscaled_mem_Icc T hT _ q.2.1.2.1).1, ?_, ?_,
        (unscaled_mem_Icc T hT _ q.2.1.2.2.1).2⟩
      · fin_cases i
        · exact unscaled_mem_Icc K hK _ q.2.1.2.2.2.1
        · exact unscaled_mem_Icc K hK _ q.2.1.2.2.2.2
        · exact unscaled_mem_Icc B hB _ q.2.2
      · change (q.1.1.1 + T) / (2 * T) ≤ (q.1.1.1 + T) / (2 * T) + 0
        exact le_add_of_nonneg_right le_rfl
      · change (q.1.1.1 + T) / (2 * T) + 0 ≤ (q.1.1.2.2.1 + T) / (2 * T)
        rw [add_zero, div_le_div_iff_of_pos_right (by positivity)]
        have hs : q.1.1.1 ≤ q.1.1.2.2.1 := q.2.1.1
        linarith
    ⟩
  -- Coordinatewise continuity gives continuity of both charts.
  have haff : ∀ R : ℝ, ∀ i : Fin (3 + 2),
      Continuous fun r : ↥(kolmogorovChentsovIndexSet 3 0) => -R + 2 * R * r.1 i :=
    fun R i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous F :=
    Continuous.subtype_mk (Continuous.prodMk (((haff T 3).prodMk
      ((haff K 0).prodMk ((haff T 4).prodMk (haff K 1))))) (haff B 2)) _
  have hGc : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  -- The inverse identities reduce to affine cancellation.
  have hlr : ∀ r, G (F r) = r := by
    intro r
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [G, F, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> field_simp [hT.ne', hK.ne', hB.ne'] <;> ring
  have hrl : ∀ q, F (G q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [G, F, Fin.isValue, Matrix.cons_val] <;>
        field_simp [hT.ne', hK.ne', hB.ne'] <;> ring
    · simp only [G, F, Fin.isValue, Matrix.cons_val]
      field_simp [hB.ne']
      ring
  refine ⟨
    { toFun := F
      invFun := G
      left_inv := hlr
      right_inv := hrl
      continuous_toFun := hFc
      continuous_invFun := hGc }, ?_⟩
  intro r
  exact ⟨rfl, rfl⟩

/-- The five-coordinate chart of `eq:fcases` identifies a normalized time gap
with the time-space gap box and temperature interval (`prop:rncont`). -/
theorem exists_timeSpaceGapBox_kc_homeomorph :
    ∀ T K B δ : ℝ, 0 < T → 0 < K → 0 < B → 0 < δ →
      ∃ e : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) ≃ₜ
          ↥(timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B),
        ∀ r, (e r).1.1 = (-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 4, -K + 2 * K * r.1 1) ∧
          (e r).1.2 = -B + 2 * B * r.1 2 := by
  intro T K B  δ hT hK hB hδ
  have hI : ∀ r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))), ∀ i, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => mem_Icc_of_mem_kcIndexSet r.2 i
  have htime : ∀ r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))),
      δ ≤ (-T + 2 * T * r.1 4) - (-T + 2 * T * r.1 3) := by
    intro r
    have h := r.2.2.2.2.1
    change r.1 3 + δ / (2 * T) ≤ r.1 4 at h
    have he : (2 * T) * (δ / (2 * T)) = δ := by field_simp [hT.ne']
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * T)]
  -- Map unit coordinates to the time-space box.
  let F : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) → ↥(timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) := fun r =>
    ⟨((-T + 2 * T * r.1 3, -K + 2 * K * r.1 0,
          -T + 2 * T * r.1 4, -K + 2 * K * r.1 1), -B + 2 * B * r.1 2), by
      refine ⟨?_, scaled_mem_Icc B hB _ (hI r 2)⟩
      refine ⟨?_, scaled_mem_Icc T hT _ (hI r 3),
        scaled_mem_Icc T hT _ (hI r 4), scaled_mem_Icc K hK _ (hI r 0),
        scaled_mem_Icc K hK _ (hI r 1), htime r⟩
      change -T + 2 * T * r.1 3 < -T + 2 * T * r.1 4
      nlinarith [htime r]⟩
  -- Normalize the box coordinates, including its time gap.
  let G : ↥(timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) → ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) := fun q =>
    ⟨![( q.1.1.2.1 + K) / (2 * K), (q.1.1.2.2.2 + K) / (2 * K),
        (q.1.2 + B) / (2 * B), (q.1.1.1 + T) / (2 * T),
        (q.1.1.2.2.1 + T) / (2 * T)], by
      refine ⟨fun i => ?_, (unscaled_mem_Icc T hT _ q.2.1.2.1).1, ?_, ?_,
        (unscaled_mem_Icc T hT _ q.2.1.2.2.1).2⟩
      · fin_cases i
        · exact unscaled_mem_Icc K hK _ q.2.1.2.2.2.1
        · exact unscaled_mem_Icc K hK _ q.2.1.2.2.2.2.1
        · exact unscaled_mem_Icc B hB _ q.2.2
      · change (q.1.1.1 + T) / (2 * T) ≤
          (q.1.1.1 + T) / (2 * T) + δ / (2 * T)
        have hd : 0 ≤ δ / (2 * T) := div_nonneg hδ.le (by positivity)
        linarith
      · change (q.1.1.1 + T) / (2 * T) + δ / (2 * T) ≤ (q.1.1.2.2.1 + T) / (2 * T)
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith [q.2.1.2.2.2.2.2]
    ⟩
  -- Coordinatewise continuity gives continuity of both charts.
  have haff : ∀ R : ℝ, ∀ i : Fin (3 + 2),
      Continuous fun r : ↥(kolmogorovChentsovIndexSet 3 (δ / (2 * T))) => -R + 2 * R * r.1 i :=
    fun R i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous F :=
    Continuous.subtype_mk (Continuous.prodMk (((haff T 3).prodMk
      ((haff K 0).prodMk ((haff T 4).prodMk (haff K 1))))) (haff B 2)) _
  have hGc : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  -- The inverse identities reduce to affine cancellation.
  have hlr : ∀ r, G (F r) = r := by
    intro r
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [G, F, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> field_simp [hT.ne', hK.ne', hB.ne'] <;> ring
  have hrl : ∀ q, F (G q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [G, F, Fin.isValue, Matrix.cons_val] <;>
        field_simp [hT.ne', hK.ne', hB.ne'] <;> ring
    · simp only [G, F, Fin.isValue, Matrix.cons_val]
      field_simp [hB.ne']
      ring
  refine ⟨
    { toFun := F
      invFun := G
      left_inv := hlr
      right_inv := hrl
      continuous_toFun := hFc
      continuous_invFun := hGc }, ?_⟩
  intro r
  exact ⟨rfl, rfl⟩

/-- At fixed temperature, the four-coordinate chart of `eq:fcases` identifies
the unit ordered domain with the time-space box (`prop:rncont`). -/
theorem exists_timeSpaceBox_fixed_kc_homeomorph :
    ∀ T K : ℝ, 0 < T → 0 < K →
      ∃ e : ↥(kolmogorovChentsovIndexSet 2 0) ≃ₜ
          ↥(timeSpaceBox T K),
        ∀ r, (e r).1 = (-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 3, -K + 2 * K * r.1 1) := by
  intro T K  hT hK
  have hI : ∀ r : ↥(kolmogorovChentsovIndexSet 2 0), ∀ i, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => mem_Icc_of_mem_kcIndexSet r.2 i
  have htime : ∀ r : ↥(kolmogorovChentsovIndexSet 2 0),
      r.1 2 ≤ r.1 3 := by
    intro r
    have h := r.2.2.2.2.1
    change r.1 2 + 0 ≤ r.1 3 at h
    simpa only [add_zero] using h
  -- Map unit coordinates to the time-space box.
  let F : ↥(kolmogorovChentsovIndexSet 2 0) → ↥(timeSpaceBox T K) := fun r =>
    ⟨(-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
          -T + 2 * T * r.1 3, -K + 2 * K * r.1 1), by
      refine ⟨?_, scaled_mem_Icc T hT _ (hI r 2),
        scaled_mem_Icc T hT _ (hI r 3), scaled_mem_Icc K hK _ (hI r 0),
        scaled_mem_Icc K hK _ (hI r 1)⟩
      change -T + 2 * T * r.1 2 ≤ -T + 2 * T * r.1 3
      nlinarith [htime r]⟩
  -- Normalize the box coordinates, including its time gap.
  let G : ↥(timeSpaceBox T K) → ↥(kolmogorovChentsovIndexSet 2 0) := fun q =>
    ⟨![( q.1.2.1 + K) / (2 * K), (q.1.2.2.2 + K) / (2 * K),
        (q.1.1 + T) / (2 * T),
        (q.1.2.2.1 + T) / (2 * T)], by
      refine ⟨fun i => ?_, (unscaled_mem_Icc T hT _ q.2.2.1).1, ?_, ?_,
        (unscaled_mem_Icc T hT _ q.2.2.2.1).2⟩
      · fin_cases i
        · exact unscaled_mem_Icc K hK _ q.2.2.2.2.1
        · exact unscaled_mem_Icc K hK _ q.2.2.2.2.2
      · change (q.1.1 + T) / (2 * T) ≤ (q.1.1 + T) / (2 * T) + 0
        exact le_add_of_nonneg_right le_rfl
      · change (q.1.1 + T) / (2 * T) + 0 ≤ (q.1.2.2.1 + T) / (2 * T)
        rw [add_zero, div_le_div_iff_of_pos_right (by positivity)]
        have hs : q.1.1 ≤ q.1.2.2.1 := q.2.1
        linarith
    ⟩
  -- Coordinatewise continuity gives continuity of both charts.
  have haff : ∀ R : ℝ, ∀ i : Fin (2 + 2),
      Continuous fun r : ↥(kolmogorovChentsovIndexSet 2 0) => -R + 2 * R * r.1 i :=
    fun R i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous F :=
    Continuous.subtype_mk (((haff T 2).prodMk
      ((haff K 0).prodMk ((haff T 3).prodMk (haff K 1))))) _
  have hGc : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  -- The inverse identities reduce to affine cancellation.
  have hlr : ∀ r, G (F r) = r := by
    intro r
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [G, F, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> field_simp [hT.ne', hK.ne'] <;> ring
  have hrl : ∀ q, F (G q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [G, F, Fin.isValue, Matrix.cons_val] <;>
        field_simp [hT.ne', hK.ne'] <;> ring
  refine ⟨
    { toFun := F
      invFun := G
      left_inv := hlr
      right_inv := hrl
      continuous_toFun := hFc
      continuous_invFun := hGc }, ?_⟩
  intro r
  rfl

/-- At fixed temperature, the four-coordinate chart of `eq:fcases` identifies
a normalized time gap with the time-space gap box (`prop:rncont`). -/
theorem exists_timeSpaceGapBox_fixed_kc_homeomorph :
    ∀ T K δ : ℝ, 0 < T → 0 < K → 0 < δ →
      ∃ e : ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))) ≃ₜ
          ↥(timeSpaceGapBox T K δ),
        ∀ r, (e r).1 = (-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
            -T + 2 * T * r.1 3, -K + 2 * K * r.1 1) := by
  intro T K  δ hT hK hδ
  have hI : ∀ r : ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))), ∀ i, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => mem_Icc_of_mem_kcIndexSet r.2 i
  have htime : ∀ r : ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))),
      δ ≤ (-T + 2 * T * r.1 3) - (-T + 2 * T * r.1 2) := by
    intro r
    have h := r.2.2.2.2.1
    change r.1 2 + δ / (2 * T) ≤ r.1 3 at h
    have he : (2 * T) * (δ / (2 * T)) = δ := by field_simp [hT.ne']
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * T)]
  -- Map unit coordinates to the time-space box.
  let F : ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))) → ↥(timeSpaceGapBox T K δ) := fun r =>
    ⟨(-T + 2 * T * r.1 2, -K + 2 * K * r.1 0,
          -T + 2 * T * r.1 3, -K + 2 * K * r.1 1), by
      refine ⟨?_, scaled_mem_Icc T hT _ (hI r 2),
        scaled_mem_Icc T hT _ (hI r 3), scaled_mem_Icc K hK _ (hI r 0),
        scaled_mem_Icc K hK _ (hI r 1), htime r⟩
      change -T + 2 * T * r.1 2 < -T + 2 * T * r.1 3
      nlinarith [htime r]⟩
  -- Normalize the box coordinates, including its time gap.
  let G : ↥(timeSpaceGapBox T K δ) → ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))) := fun q =>
    ⟨![( q.1.2.1 + K) / (2 * K), (q.1.2.2.2 + K) / (2 * K),
        (q.1.1 + T) / (2 * T),
        (q.1.2.2.1 + T) / (2 * T)], by
      refine ⟨fun i => ?_, (unscaled_mem_Icc T hT _ q.2.2.1).1, ?_, ?_,
        (unscaled_mem_Icc T hT _ q.2.2.2.1).2⟩
      · fin_cases i
        · exact unscaled_mem_Icc K hK _ q.2.2.2.2.1
        · exact unscaled_mem_Icc K hK _ q.2.2.2.2.2.1
      · change (q.1.1 + T) / (2 * T) ≤
          (q.1.1 + T) / (2 * T) + δ / (2 * T)
        have hd : 0 ≤ δ / (2 * T) := div_nonneg hδ.le (by positivity)
        linarith
      · change (q.1.1 + T) / (2 * T) + δ / (2 * T) ≤ (q.1.2.2.1 + T) / (2 * T)
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith [q.2.2.2.2.2.2]
    ⟩
  -- Coordinatewise continuity gives continuity of both charts.
  have haff : ∀ R : ℝ, ∀ i : Fin (2 + 2),
      Continuous fun r : ↥(kolmogorovChentsovIndexSet 2 (δ / (2 * T))) => -R + 2 * R * r.1 i :=
    fun R i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous F :=
    Continuous.subtype_mk (((haff T 2).prodMk
      ((haff K 0).prodMk ((haff T 3).prodMk (haff K 1))))) _
  have hGc : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  -- The inverse identities reduce to affine cancellation.
  have hlr : ∀ r, G (F r) = r := by
    intro r
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [G, F, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> field_simp [hT.ne', hK.ne'] <;> ring
  have hrl : ∀ q, F (G q) = q := by
    intro q
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [G, F, Fin.isValue, Matrix.cons_val] <;>
        field_simp [hT.ne', hK.ne'] <;> ring
  refine ⟨
    { toFun := F
      invFun := G
      left_inv := hlr
      right_inv := hrl
      continuous_toFun := hFc
      continuous_invFun := hGc }, ?_⟩
  intro r
  rfl

end GreensCDRP
end
