module

public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import KPZErgodicity.Main.Shape.CesaroRecoveryFlanks
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace KPZErgodicity

universe u

/-- The CDRP Chapman–Kolmogorov identity for a point-source ratio, including
integrability of the divided kernel (Bus-bnds2, KE44 and KE46). -/
theorem point_source_ratio_chapman_kolmogorov_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : Ω → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r z s x t y ratio : ℝ) (hrs : r < s) (hst : s < t),
      is_point_source_ratio (Z ω) r z s x t y ratio →
      Integrable (fun w : ℝ => AppendixC.green (Z ω) s w t y hst *
        (AppendixC.green (Z ω) r z s w hrs / AppendixC.green (Z ω) r z s x hrs)) ∧
      ratio = ∫ w : ℝ, AppendixC.green (Z ω) s w t y hst *
        (AppendixC.green (Z ω) r z s w hrs / AppendixC.green (Z ω) r z s x hrs) := by
  -- Divide the literal Green convolution by the positive reference kernel.
  filter_upwards [green_chapman_kolmogorov_ae Ω P W hW Z hZ] with ω hck
  intro r z s x t y ratio hrs hst hratio
  obtain ⟨_, _, _, hratio⟩ := hratio
  obtain ⟨hi, he⟩ := hck r z s t y hrs hst
  constructor
  · simpa only [mul_div_assoc] using hi.div_const (AppendixC.green (Z ω) r z s x hrs)
  · rw [hratio, he, ← integral_div]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [mul_div_assoc]

/-- The CDRP cross-time upper bound follows from the same-time flank bounds
and the literal recovery masses (Bus-bnds2, KE44). -/
theorem cross_time_flank_upper_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : Ω → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r z s x t y eps ratio sum : ℝ) (_hrs : r < s) (hst : s < t)
      (upper lower : ContinuousCocycle),
      green_positive (Z ω) →
      is_point_source_ratio (Z ω) r z s x t y ratio →
      is_flank_recovery_sum (Z ω) upper lower ⟨(s,x,t,y), hst⟩ sum →
      (∀ w, x < w → ∃ v, is_point_source_ratio (Z ω) r z s x s w v ∧
        v ≤ (1 + eps) * Real.exp (upper ((s,x),(s,w)))) →
      (∀ w, w < x → ∃ v, is_point_source_ratio (Z ω) r z s x s w v ∧
        v ≤ (1 + eps) * Real.exp (lower ((s,x),(s,w)))) →
      ratio ≤ (1 + eps) * sum := by
  filter_upwards [point_source_ratio_chapman_kolmogorov_ae Ω P W hW Z hZ] with ω hck
  intro r z s x t y eps ratio sum hrs hst upper lower hz hratio hsum hright hleft
  obtain ⟨right, left, hr, hl, rfl⟩ := hsum
  change IntegrableOn (signedRecoveryIntegrand (Z ω) upper s x s t y hst) (Set.Ici x) ∧
    right = ∫ w in Set.Ici x, signedRecoveryIntegrand (Z ω) upper s x s t y hst w at hr
  change IntegrableOn (signedRecoveryIntegrand (Z ω) lower s x s t y hst) (Set.Iic x) ∧
    left = ∫ w in Set.Iic x, signedRecoveryIntegrand (Z ω) lower s x s t y hst w at hl
  let f : ℝ → ℝ := fun w => AppendixC.green (Z ω) s w t y hst *
    (AppendixC.green (Z ω) r z s w hrs / AppendixC.green (Z ω) r z s x hrs)
  obtain ⟨hf, hratio_eq⟩ := hck r z s x t y ratio hrs hst hratio
  have hp (w : ℝ) : 0 ≤ AppendixC.green (Z ω) s w t y hst := by
    change 0 ≤ GreensCDRP.heat (t-s) (y-w) * (Z ω) (⟨(s,w,t,y), hst.le⟩, 1)
    exact (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _) (hz _)).le
  -- Integrate the two same-time upper estimates on the open half-lines.
  have hupper : (∫ w in Set.Ioi x, f w) ≤ (1 + eps) * right := by
    rw [hr.2, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply integral_mono_ae hf.integrableOn ((hr.1.mono_set Set.Ioi_subset_Ici_self).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    obtain ⟨v, ⟨_, _, _, hv⟩, hbound⟩ := hright w hw
    change f w ≤ (1 + eps) * signedRecoveryIntegrand (Z ω) upper s x s t y hst w
    rw [hv] at hbound
    change AppendixC.green (Z ω) s w t y hst * _ ≤
      (1 + eps) * (AppendixC.green (Z ω) s w t y hst * _)
    nlinarith only [mul_nonneg (hp w) (sub_nonneg.mpr hbound)]
  have hlower : (∫ w in Set.Iio x, f w) ≤ (1 + eps) * left := by
    rw [hl.2, integral_Iic_eq_integral_Iio, ← integral_const_mul]
    apply integral_mono_ae hf.integrableOn ((hl.1.mono_set Set.Iio_subset_Iic_self).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
    obtain ⟨v, ⟨_, _, _, hv⟩, hbound⟩ := hleft w hw
    change f w ≤ (1 + eps) * signedRecoveryIntegrand (Z ω) lower s x s t y hst w
    rw [hv] at hbound
    change AppendixC.green (Z ω) s w t y hst * _ ≤
      (1 + eps) * (AppendixC.green (Z ω) s w t y hst * _)
    nlinarith only [mul_nonneg (hp w) (sub_nonneg.mpr hbound)]
  -- The common endpoint has zero Lebesgue measure.
  rw [← integral_Ici_eq_integral_Ioi] at hupper
  have hsplit : (∫ w, f w) = (∫ w in Set.Iio x, f w) + ∫ w in Set.Ici x, f w := by
    simpa only [Set.compl_Iio] using (integral_add_compl measurableSet_Iio hf).symm
  change ratio = ∫ w, f w at hratio_eq
  rw [hratio_eq, hsplit, mul_add]
  linarith only [hupper, hlower]

/-- Reversing a CDRP same-time ratio yields the pointwise lower factor used
on a truncated flank (Bus-bnds2, KE46). -/
theorem point_source_ratio_lower_of_reverse
    (g : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (hadd : ∀ p q v : ℝ × ℝ, b (p,q) + b (q,v) = b (p,v))
    (r z s x w eps forward reverse : ℝ)
    (hf : is_point_source_ratio g r z s x s w forward)
    (hr : is_point_source_ratio g r z s w s x reverse)
    (hbound : reverse ≤ (1 + eps) * Real.exp (b ((s,w),(s,x)))) :
    (1 + eps)⁻¹ * Real.exp (b ((s,x),(s,w))) ≤ forward := by
  obtain ⟨hrs, _, hx, hf⟩ := hf
  obtain ⟨_, _, hw, hr⟩ := hr
  -- Additivity reverses the exponent of the flank cocycle.
  have hzero := hadd (s,x) (s,x) (s,x)
  have hback := hadd (s,x) (s,w) (s,x)
  have hrev : b ((s,x),(s,w)) = -b ((s,w),(s,x)) := by
    linarith only [hzero, hback]
  -- Reciprocal monotonicity reverses the same-time upper inequality.
  have hreversepos : 0 < reverse := by
    rw [hr]
    exact div_pos hx hw
  have hinv := one_div_le_one_div_of_le hreversepos hbound
  rw [hf, hrev, Real.exp_neg]
  rw [hr] at hinv
  have hident : 1 / (AppendixC.green g r z s x hrs / AppendixC.green g r z s w hrs) =
      AppendixC.green g r z s w hrs / AppendixC.green g r z s x hrs := by
    field_simp
  rw [hident] at hinv
  simpa only [one_div, mul_inv_rev, mul_comm] using hinv

/-- On a finite interval, reversed CDRP same-time bounds give the lower
Chapman–Kolmogorov comparison with the literal truncated masses (Bus-bnds2, KE46). -/
theorem cross_time_flank_lower_truncated_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : Ω → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r z s x t y eps ratio right left : ℝ)
      (_hrs : r < s) (hst : s < t) (M : ℝ≥0) (lower upper : ContinuousCocycle),
      |x| < (M : ℝ) → green_positive (Z ω) →
      (∀ p q v : ℝ × ℝ, lower (p,q) + lower (q,v) = lower (p,v)) →
      (∀ p q v : ℝ × ℝ, upper (p,q) + upper (q,v) = upper (p,v)) →
      is_point_source_ratio (Z ω) r z s x t y ratio →
      is_right_recovery_integral (Z ω) lower (M : RecoveryCutoff) ⟨(s,x,t,y),hst⟩ right →
      is_left_recovery_integral (Z ω) upper (M : RecoveryCutoff) ⟨(s,x,t,y),hst⟩ left →
      (∀ w, x < w → w ≤ M → ∃ v, is_point_source_ratio (Z ω) r z s w s x v ∧
        v ≤ (1 + eps) * Real.exp (lower ((s,w),(s,x)))) →
      (∀ w, -(M : ℝ) ≤ w → w < x → ∃ v, is_point_source_ratio (Z ω) r z s w s x v ∧
        v ≤ (1 + eps) * Real.exp (upper ((s,w),(s,x)))) →
      (1 + eps)⁻¹ * (right + left) ≤ ratio := by
  filter_upwards [point_source_ratio_chapman_kolmogorov_ae Ω P W hW Z hZ] with ω hck
  intro r z s x t y eps ratio right left hrs hst M lower upper hx hz haddl haddu hratio hr hl hright hleft
  have hxl : -(M : ℝ) ≤ x := le_of_lt ((abs_lt.mp hx).1)
  have hxr : x ≤ (M : ℝ) := le_of_lt ((abs_lt.mp hx).2)
  change IntervalIntegrable (signedRecoveryIntegrand (Z ω) lower s x s t y hst) volume x M ∧
    right = ∫ w in x..(M : ℝ), signedRecoveryIntegrand (Z ω) lower s x s t y hst w at hr
  change IntervalIntegrable (signedRecoveryIntegrand (Z ω) upper s x s t y hst) volume (-M : ℝ) x ∧
    left = ∫ w in -(M : ℝ)..x, signedRecoveryIntegrand (Z ω) upper s x s t y hst w at hl
  let f : ℝ → ℝ := fun w => AppendixC.green (Z ω) s w t y hst *
    (AppendixC.green (Z ω) r z s w hrs / AppendixC.green (Z ω) r z s x hrs)
  obtain ⟨hf, hratio_eq⟩ := hck r z s x t y ratio hrs hst hratio
  have hp (a b c d : ℝ) (hab : a < c) : 0 < AppendixC.green (Z ω) a b c d hab := by
    change 0 < GreensCDRP.heat (c-a) (d-b) * (Z ω) (⟨(a,b,c,d), hab.le⟩, 1)
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _) (hz _)
  have hnonneg (w : ℝ) : 0 ≤ f w := by
    exact mul_nonneg (hp s w t y hst).le (div_nonneg (hp r z s w hrs).le (hp r z s x hrs).le)
  -- Reverse each same-time estimate at the bounded anchor w.
  have hpoint (b : ContinuousCocycle)
      (hb : ∀ p q v : ℝ × ℝ, b (p,q) + b (q,v) = b (p,v))
      (w v : ℝ) (hv : is_point_source_ratio (Z ω) r z s w s x v)
      (hbound : v ≤ (1 + eps) * Real.exp (b ((s,w),(s,x)))) :
      (1 + eps)⁻¹ * signedRecoveryIntegrand (Z ω) b s x s t y hst w ≤ f w := by
    have hforward : is_point_source_ratio (Z ω) r z s x s w
        (AppendixC.green (Z ω) r z s w hrs / AppendixC.green (Z ω) r z s x hrs) :=
      ⟨hrs, hrs, hp r z s x hrs, rfl⟩
    have h := point_source_ratio_lower_of_reverse (Z ω) b hb r z s x w eps _ v hforward hv hbound
    change (1 + eps)⁻¹ * (AppendixC.green (Z ω) s w t y hst * _) ≤
      AppendixC.green (Z ω) s w t y hst * _
    nlinarith only [mul_nonneg (hp s w t y hst).le (sub_nonneg.mpr h)]
  -- Integrate separately on the two finite intervals.
  have hR : (1 + eps)⁻¹ * right ≤ ∫ w in x..(M : ℝ), f w := by
    rw [hr.2, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hxr (hr.1.const_mul _) hf.intervalIntegrable
    intro w hw
    obtain ⟨v, hv, hbound⟩ := hright w hw.1 hw.2.le
    exact hpoint lower haddl w v hv hbound
  have hL : (1 + eps)⁻¹ * left ≤ ∫ w in -(M : ℝ)..x, f w := by
    rw [hl.2, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hxl (hl.1.const_mul _) hf.intervalIntegrable
    intro w hw
    obtain ⟨v, hv, hbound⟩ := hleft w hw.1.le hw.2
    exact hpoint upper haddu w v hv hbound
  -- The truncated convolution is bounded by the full nonnegative integral.
  have hwhole : (∫ w in -(M : ℝ)..(M : ℝ), f w) ≤ ∫ w, f w := by
    rw [intervalIntegral.integral_of_le (hxl.trans hxr)]
    exact setIntegral_le_integral hf (Filter.Eventually.of_forall hnonneg)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := f) (a := -(M : ℝ)) (b := x) (c := (M : ℝ)) hf.intervalIntegrable hf.intervalIntegrable
  change ratio = ∫ w, f w at hratio_eq
  rw [mul_add, hratio_eq]
  linarith only [hL, hR, hwhole, hsplit]

/-- The literal finite recovery masses from `recovery_integrals_finite_continuous`
retain a common relative lower factor on the endpoint box (Bus-bnds2, KE46). -/
theorem recovery_flank_truncation_compact_factor
    (g : GreensCDRP.NormalizedGreenFunction) (hg : green_positive g)
    (lower upper : ContinuousCocycle)
    (right left : C(RecoveryEndpoint, ℝ))
    (hright : ∀ q, is_right_recovery_integral g lower none q (right q))
    (hleft : ∀ q, is_left_recovery_integral g upper none q (left q))
    (C tau eps : ℝ) (htau : 0 < tau) (heps : 0 < eps) :
    ∃ M : ℝ≥0, C < (M : ℝ) ∧
      ∀ q ∈ recoveryEndpointCompact C tau, ∃ R L : ℝ,
        is_right_recovery_integral g lower (M : RecoveryCutoff) q R ∧
        is_left_recovery_integral g upper (M : RecoveryCutoff) q L ∧
        (1 + eps)⁻¹ * (right q + left q) ≤ R + L := by
  classical
  have compare (b : ContinuousCocycle) (F : ℕ → C(RecoveryEndpoint, ℝ))
      (G : C(RecoveryEndpoint, ℝ)) (S : RecoveryEndpoint → ℕ → Set ℝ)
      (hS : ∀ q n, MeasurableSet (S q n)) (hmono : ∀ q, Monotone (S q))
      (hF : ∀ q ∈ recoveryEndpointCompact C tau, ∀ n,
        F n q = ∫ w in S q n, signedRecoveryIntegrand g b q.1.1 q.1.2.1
          q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w)
      (hG : ∀ q, IntegrableOn (signedRecoveryIntegrand g b q.1.1 q.1.2.1
          q.1.1 q.1.2.2.1 q.1.2.2.2 q.2) (⋃ n, S q n) ∧
        G q = ∫ w in ⋃ n, S q n, signedRecoveryIntegrand g b q.1.1 q.1.2.1
          q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w)
      (hvol : ∀ q, volume (⋃ n, S q n) ≠ 0) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ recoveryEndpointCompact C tau,
        (1 + eps)⁻¹ * G q ≤ F n q := by
    have hpos (q : RecoveryEndpoint) (w : ℝ) : 0 <
        signedRecoveryIntegrand g b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w := by
      have ht : q.1.1 < q.1.2.2.1 := q.2
      change 0 < GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
        g (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), ht.le⟩, 1) * _
      exact mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _)
        (hg _)) (Real.exp_pos _)
    -- The full domain has positive measure and the kernel is strictly positive.
    have hp (q : RecoveryEndpoint) : 0 < G q := by
      have hs : Function.support (signedRecoveryIntegrand g b q.1.1 q.1.2.1
          q.1.1 q.1.2.2.1 q.1.2.2.2 q.2) = Set.univ := by
        ext w
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (hpos q w).ne'
      rw [(hG q).2, integral_pos_iff_support_of_nonneg (fun w => (hpos q w).le) (hG q).1, hs]
      simpa only [Measure.restrict_apply_univ] using (pos_iff_ne_zero.mpr (hvol q))
    -- The positive integrand gives monotonicity on the increasing domains.
    have hord : ∀ q ∈ recoveryEndpointCompact C tau, Monotone (fun n => F n q) := by
      intro q hq i j hij
      change F i q ≤ F j q
      rw [hF q hq i, hF q hq j]
      apply setIntegral_mono_set ((hG q).1.mono_set (Set.subset_iUnion (S q) j))
      · exact Eventually.of_forall fun w => (hpos q w).le
      · exact Eventually.of_forall fun _ hw => hmono q hij hw
    -- The union of the domains gives the full mass, so Dini gives the relative bound.
    have hlim : ∀ q ∈ recoveryEndpointCompact C tau,
        Tendsto (fun n => F n q) atTop (𝓝 (G q)) := by
      intro q hq
      simp_rw [hF q hq, (hG q).2]
      exact tendsto_setIntegral_of_monotone (hS q) (hmono q) (hG q).1
    obtain ⟨N, hN⟩ := recovery_flank_compact_factor _ (isCompact_recoveryEndpointCompact C tau htau)
      (fun n q => F n q) G (fun n => (F n).continuous.continuousOn)
      G.continuous.continuousOn (Or.inl hord) hlim (fun q _ => hp q) eps heps
    exact ⟨N, fun n hn q hq => (hN n hn q hq).1⟩
  -- Shift the natural cutoffs so that all endpoint anchors lie strictly inside.
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let M (n : ℕ) : ℝ≥0 := ((k + n : ℕ) : ℝ≥0)
  have hM (n : ℕ) : C < (M n : ℝ) := by
    exact hk.trans_le (by simp [M])
  have hmonoM : Monotone (fun n => (M n : ℝ)) := by
    intro i j hij
    change ((k + i : ℕ) : ℝ) ≤ ((k + j : ℕ) : ℝ)
    exact_mod_cast Nat.add_le_add_left hij k
  choose R _ hR using fun n => recovery_integrals_finite_continuous g lower (M n)
  choose _ L hL using fun n => recovery_integrals_finite_continuous g upper (M n)
  let SR (q : RecoveryEndpoint) (n : ℕ) := Set.Ioc q.1.2.1 (M n : ℝ)
  let SL (q : RecoveryEndpoint) (n : ℕ) := Set.Ioc (-(M n : ℝ)) q.1.2.1
  -- The intervals exhaust the two half-lines, up to the null point at the anchor.
  have exhaust (w : ℝ) : ∃ n, w < (M n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt w
    exact ⟨n, hn.trans_le (show (n : ℝ) ≤ ((k + n : ℕ) : ℝ) by
      exact_mod_cast Nat.le_add_left n k)⟩
  have hSR (q : RecoveryEndpoint) : (⋃ n, SR q n) = Set.Ioi q.1.2.1 := by
    ext w
    simp only [SR, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx =>
      let ⟨n, hn⟩ := exhaust w; ⟨n, hx, hn.le⟩⟩
  have hSL (q : RecoveryEndpoint) : (⋃ n, SL q n) = Set.Iic q.1.2.1 := by
    ext w
    simp only [SL, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx =>
      let ⟨n, hn⟩ := exhaust (-w); ⟨n, neg_lt.mp hn, hx⟩⟩
  have hxr (q : RecoveryEndpoint) (hq : q ∈ recoveryEndpointCompact C tau) (n : ℕ) :
      |q.1.2.1| < (M n : ℝ) := hq.2.1.trans_lt (hM n)
  obtain ⟨NR, hNR⟩ := compare lower R right SR (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ hij _ hw => ⟨hw.1, hw.2.trans (hmonoM hij)⟩)
    (fun q hq n => by
      rw [(hR n q).1.2, intervalIntegral.integral_of_le (abs_lt.mp (hxr q hq n)).2.le])
    (fun q => by
      rw [hSR]
      exact ⟨(hright q).1.mono_set Set.Ioi_subset_Ici_self,
        (hright q).2.trans integral_Ici_eq_integral_Ioi⟩)
    (fun q => by rw [hSR, Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  obtain ⟨NL, hNL⟩ := compare upper L left SL (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ hij _ hw => ⟨(neg_le_neg (hmonoM hij)).trans_lt hw.1, hw.2⟩)
    (fun q hq n => by
      rw [(hL n q).2.2, intervalIntegral.integral_of_le (abs_lt.mp (hxr q hq n)).1.le])
    (fun q => by rw [hSL]; exact hleft q)
    (fun q => by rw [hSL, Real.volume_Iic]; exact ENNReal.top_ne_zero)
  -- One cutoff satisfies both relative comparisons on the entire box.
  refine ⟨M (max NR NL), hM _, fun q hq => ⟨R _ q, L _ q, (hR _ q).1, (hL _ q).2, ?_⟩⟩
  rw [mul_add]
  exact add_le_add (hNR _ (le_max_left _ _) q hq) (hNL _ (le_max_right _ _) q hq)

/-- The KE46 lower comparison with full recovery masses on the endpoint box.
The reversed same-time comparisons are required only at anchors within the
single cutoff chosen by `recovery_flank_truncation_compact_factor`. -/
theorem cross_time_flank_lower_compact_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : Ω → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lower upper : ContinuousCocycle) (right left : C(RecoveryEndpoint, ℝ)),
      green_positive (Z ω) →
      (∀ p q v : ℝ × ℝ, lower (p,q) + lower (q,v) = lower (p,v)) →
      (∀ p q v : ℝ × ℝ, upper (p,q) + upper (q,v) = upper (p,v)) →
      (∀ q, is_right_recovery_integral (Z ω) lower none q (right q)) →
      (∀ q, is_left_recovery_integral (Z ω) upper none q (left q)) →
      ∀ (C tau eps : ℝ), 0 < tau → 0 < eps →
      ∃ M : ℝ≥0, C < (M : ℝ) ∧
        ∀ q ∈ recoveryEndpointCompact C tau, ∀ (r z ratio sum : ℝ), r < q.1.1 →
          is_point_source_ratio (Z ω) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio →
          is_flank_recovery_sum (Z ω) lower upper q sum →
          (∀ w, q.1.2.1 < w → w ≤ M →
            ∃ v, is_point_source_ratio (Z ω) r z q.1.1 w q.1.1 q.1.2.1 v ∧
              v ≤ (1 + eps) * Real.exp (lower ((q.1.1,w),(q.1.1,q.1.2.1)))) →
          (∀ w, -(M : ℝ) ≤ w → w < q.1.2.1 →
            ∃ v, is_point_source_ratio (Z ω) r z q.1.1 w q.1.1 q.1.2.1 v ∧
              v ≤ (1 + eps) * Real.exp (upper ((q.1.1,w),(q.1.1,q.1.2.1)))) →
          ((1 + eps) ^ 2)⁻¹ * sum ≤ ratio := by
  filter_upwards [cross_time_flank_lower_truncated_ae Ω P W hW Z hZ] with ω htrunc
  intro lower upper right left hg haddl haddu hr hl C tau eps htau heps
  -- Select one cutoff before choosing the endpoint or the point-source ratio.
  obtain ⟨M, hM, hcut⟩ := recovery_flank_truncation_compact_factor (Z ω) hg lower upper
    right left hr hl C tau eps htau heps
  refine ⟨M, hM, ?_⟩
  intro q hq r z ratio sum hrs hratio hsum hright hleft
  obtain ⟨R, L, hR, hL, hmass⟩ := hcut q hq
  obtain ⟨fullR, fullL, hfR, hfL, rfl⟩ := hsum
  -- The literal integral equalities identify the masses in the recovery sum.
  have hfullR : fullR = right q := hfR.2.trans (hr q).2.symm
  have hfullL : fullL = left q := hfL.2.trans (hl q).2.symm
  rw [hfullR, hfullL]
  -- Multiply the two inverse factors from truncation and semigroup comparison.
  have hbound := htrunc r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 eps ratio R L hrs q.2
    M lower upper (hq.2.1.trans_lt hM) hg haddl haddu hratio hR hL hright hleft
  have hfac : 0 ≤ (1 + eps)⁻¹ := by positivity
  calc
    ((1 + eps) ^ 2)⁻¹ * (right q + left q) =
        (1 + eps)⁻¹ * ((1 + eps)⁻¹ * (right q + left q)) := by
          rw [pow_two, mul_inv_rev, mul_assoc]
    _ ≤ (1 + eps)⁻¹ * (R + L) := mul_le_mul_of_nonneg_left hmass hfac
    _ ≤ ratio := hbound

end KPZErgodicity

end
