module

public import KPZErgodicity.Main.Busemann.BrownianStartExitTilt
public import KPZErgodicity.Main.StrictEdges.StrictGreenPropagation

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

-- Rank two gives the non-strict crossing, including coincident endpoints and sources.
private theorem brownian_ratio_mono (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (S t x y : ℝ) (hst : S < t) (hxy : x ≤ y) :
    Monotone (fun v => AppendixC.green z S v t y hst / AppendixC.green z S v t x hst) := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  rcases hxy.eq_or_lt with rfl | hxy
  · simp only [div_self (ne_of_gt (brownian_exit_green_pos z hz S t x u hst)),
      div_self (ne_of_gt (brownian_exit_green_pos z hz S t x v hst)), le_refl]
  · apply (div_le_div_iff₀ (brownian_exit_green_pos z hz S t x u hst)
      (brownian_exit_green_pos z hz S t x v hst)).2
    -- Apply the accepted rank-two determinant after clearing positive denominators.
    have h := strict_green_determinant z hz S t hst u v x y huv hxy
    nlinarith only [h]

/-- The rank-two crossing and `brownian_exit_partition_certificates` bracket a
Brownian-start value ratio by point-source ratios with exact exterior corrections. -/
theorem brownian_start_ratio_exit_bracket (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (B : C(ℝ, ℝ)) (S t x y a lo hi : ℝ) (hst : S < t) (hxy : x ≤ y)
    (hband : lo < hi) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z B a S u) :
    let f := fun p v => AppendixC.green z S v t p hst * Real.exp (B v + a * v)
    let H := fun p => brownianStartValue S u t hst.le p
    let J := fun p => ∫ v in (Set.Ioo lo hi)ᶜ, f p v
    let Q := fun v => AppendixC.green z S v t y hst / AppendixC.green z S v t x hst
    (∀ p, Integrable (f p) ∧ 0 < H p ∧ H p = ∫ v, f p v) ∧
    (∀ p, IntegrableOn (f p) (Set.Ioo lo hi) ∧
      IntegrableOn (f p) (Set.Ioo lo hi)ᶜ ∧
      0 < ∫ v in Set.Ioo lo hi, f p v ∧ 0 < J p) ∧
    Q lo * (1 - J x / H x) ≤ H y / H x ∧
    (H y / H x) * (1 - J y / H y) ≤ Q hi := by
  dsimp only
  let f := fun p v => AppendixC.green z S v t p hst * Real.exp (B v + a * v)
  let H := fun p => brownianStartValue S u t hst.le p
  let J := fun p => ∫ v in (Set.Ioo lo hi)ᶜ, f p v
  let Q := fun v => AppendixC.green z S v t y hst / AppendixC.green z S v t x hst
  change (∀ p, Integrable (f p) ∧ 0 < H p ∧ H p = ∫ v, f p v) ∧
    (∀ p, IntegrableOn (f p) (Set.Ioo lo hi) ∧
      IntegrableOn (f p) (Set.Ioo lo hi)ᶜ ∧
      0 < ∫ v in Set.Ioo lo hi, f p v ∧ 0 < J p) ∧
    Q lo * (1 - J x / H x) ≤ H y / H x ∧
    (H y / H x) * (1 - J y / H y) ≤ Q hi
  have hc (p : ℝ) : Integrable (f p) ∧ 0 < H p ∧ H p = ∫ v, f p v :=
    brownian_exit_partition_certificates z B a S t p hst u hu
  have hp (p v : ℝ) : 0 < f p v := mul_pos
    (brownian_exit_green_pos z hz S t p v hst) (Real.exp_pos _)
  -- Restrict the full integrable partition; the open band has positive mass.
  have hs (p : ℝ) : IntegrableOn (f p) (Set.Ioo lo hi) ∧
      IntegrableOn (f p) (Set.Ioo lo hi)ᶜ ∧
      0 < ∫ v in Set.Ioo lo hi, f p v ∧ 0 < J p := by
    refine ⟨(hc p).1.integrableOn, (hc p).1.integrableOn, ?_, ?_⟩
    · apply (setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun v => (hp p v).le)) (hc p).1.integrableOn).2
      have hsupport : Function.support (f p) = Set.univ := by
        ext v
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact ne_of_gt (hp p v)
      rw [hsupport, Set.univ_inter, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hband)
    · apply (setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun v => (hp p v).le)) (hc p).1.integrableOn).2
      have hsupport : Function.support (f p) = Set.univ := by
        ext v
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact ne_of_gt (hp p v)
      rw [hsupport, Set.univ_inter]
      have hsub : Set.Ioo hi (hi + 1) ⊆ (Set.Ioo lo hi)ᶜ := by
        intro v hv hvband
        linarith [hv.1, hvband.2]
      have hpos : 0 < volume (Set.Ioo hi (hi + 1)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hpos (measure_mono hsub)
  -- The rank-two determinant compares each band integrand with the endpoint ratios.
  have hmono := brownian_ratio_mono z hz S t x y hst hxy
  have heq (v : ℝ) : Q v * f x v = f y v := by
    dsimp [Q, f]
    field_simp [ne_of_gt (brownian_exit_green_pos z hz S t x v hst)]
  have hl : Q lo * (∫ v in Set.Ioo lo hi, f x v) ≤
      ∫ v in Set.Ioo lo hi, f y v := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hc x).1.const_mul _).integrableOn (hs y).1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [← heq v]
    exact mul_le_mul_of_nonneg_right (hmono hv.1.le) (hp x v).le
  have hr : (∫ v in Set.Ioo lo hi, f y v) ≤
      Q hi * (∫ v in Set.Ioo lo hi, f x v) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hs y).1 ((hc x).1.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [← heq v]
    exact mul_le_mul_of_nonneg_right (hmono hv.2.le) (hp x v).le
  have hsplit (p : ℝ) : (∫ v in Set.Ioo lo hi, f p v) + J p = H p := by
    dsimp [J]
    rw [integral_add_compl (s := Set.Ioo lo hi) measurableSet_Ioo (hc p).1, ← (hc p).2.2]
  -- The lower estimate retains the denominator mass; the upper retains the numerator mass.
  have hqx : 0 ≤ Q hi := (div_pos (brownian_exit_green_pos z hz S t y hi hst)
    (brownian_exit_green_pos z hz S t x hi hst)).le
  have hx := (hc x).2.1
  have hy := (hc y).2.1
  have hjx := (hs x).2.2.2.le
  have hjy := (hs y).2.2.2.le
  have hxsplit := hsplit x
  have hysplit := hsplit y
  have hbx : (∫ v in Set.Ioo lo hi, f x v) = H x - J x := by linarith only [hxsplit]
  have hby : (∫ v in Set.Ioo lo hi, f y v) = H y - J y := by linarith only [hysplit]
  rw [hbx, hby] at hl hr
  refine ⟨hc, hs, ?_, ?_⟩
  · apply (le_div_iff₀ hx).2
    have : Q lo * (H x - J x) ≤ H y := by nlinarith only [hl, hysplit, hxsplit, hjy]
    field_simp
    nlinarith only [this]
  · have : H y - J y ≤ Q hi * H x := by
      nlinarith only [hr, hxsplit, hysplit, hjx, hqx]
    have h : H y / H x * (1 - J y / H y) = (H y - J y) / H x := by
      field_simp [ne_of_gt hx, ne_of_gt hy]
    rw [h]
    exact (div_le_iff₀ hx).2 this

/-- The deterministic squeeze following `brownian_start_ratio_exit_bracket` requires
both exterior fractions and both point-source endpoint limits. -/
theorem brownian_start_ratio_exit_tendsto
    (z : ℕ → GreensCDRP.NormalizedGreenFunction)
    (hz : ∀ n, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (z n))
    (B : ℕ → C(ℝ, ℝ)) (S t x y a lo hi : ℕ → ℝ)
    (hst : ∀ n, S n < t n) (hxy : ∀ n, x n ≤ y n) (hband : ∀ n, lo n < hi n)
    (u : ℕ → BrownianStartSolution)
    (hu : ∀ n, is_brownian_start_solution (z n) (B n) (a n) (S n) (u n))
    (c : ℝ)
    (hJx : Tendsto (fun n => (∫ v in (Set.Ioo (lo n) (hi n))ᶜ,
      AppendixC.green (z n) (S n) v (t n) (x n) (hst n) *
        Real.exp (B n v + a n * v)) / brownianStartValue (S n) (u n) (t n) (hst n).le (x n)) atTop (𝓝 0))
    (hJy : Tendsto (fun n => (∫ v in (Set.Ioo (lo n) (hi n))ᶜ,
      AppendixC.green (z n) (S n) v (t n) (y n) (hst n) *
        Real.exp (B n v + a n * v)) / brownianStartValue (S n) (u n) (t n) (hst n).le (y n)) atTop (𝓝 0))
    (hlo : Tendsto (fun n => AppendixC.green (z n) (S n) (lo n) (t n) (y n) (hst n) /
      AppendixC.green (z n) (S n) (lo n) (t n) (x n) (hst n)) atTop (𝓝 c))
    (hhi : Tendsto (fun n => AppendixC.green (z n) (S n) (hi n) (t n) (y n) (hst n) /
      AppendixC.green (z n) (S n) (hi n) (t n) (x n) (hst n)) atTop (𝓝 c)) :
    Tendsto (fun n => brownianStartValue (S n) (u n) (t n) (hst n).le (y n) /
      brownianStartValue (S n) (u n) (t n) (hst n).le (x n)) atTop (𝓝 c) := by
  -- The retained numerator fraction tends to one and is eventually positive.
  have hret := (tendsto_const_nhds (x := (1 : ℝ))).sub hJy
  have hpositive : ∀ᶠ n in atTop, 0 < 1 - (∫ v in (Set.Ioo (lo n) (hi n))ᶜ,
      AppendixC.green (z n) (S n) v (t n) (y n) (hst n) *
        Real.exp (B n v + a n * v)) / brownianStartValue (S n) (u n) (t n) (hst n).le (y n) :=
    hret.eventually (eventually_gt_nhds (by norm_num))
  -- Squeeze between the lower product and the upper quotient.
  have hl := hlo.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hJx)
  have hr := hhi.div hret (by norm_num)
  have hl' := hl
  simp only [sub_zero, mul_one] at hl'
  have hr' := hr
  simp only [sub_zero, div_one] at hr'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hr'
  · filter_upwards [] with n
    exact (brownian_start_ratio_exit_bracket (z n) (hz n) (B n) (S n) (t n) (x n)
      (y n) (a n) (lo n) (hi n) (hst n) (hxy n) (hband n) (u n) (hu n)).2.2.1
  · filter_upwards [hpositive] with n hn
    apply (le_div_iff₀ hn).2
    exact (brownian_start_ratio_exit_bracket (z n) (hz n) (B n) (S n) (t n) (x n)
      (y n) (a n) (lo n) (hi n) (hst n) (hxy n) (hband n) (u n) (hu n)).2.2.2

end KPZErgodicity

end
