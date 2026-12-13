module

public import KPZErgodicity.Main.Busemann.DenseSpatialSideProfiles
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZErgodicity

open Filter MeasureTheory
open scoped Topology

private theorem dense_side_flank_bounds (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f) (g : ℝ → BusemannSign → ℝ)
    (hl : ∀ l, Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] l))
      (𝓝 (g l .minus)))
    (hr : ∀ l, Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] l))
      (𝓝 (g l .plus))) :
    (∀ (a : DenseSlopeIndex D) (mu : ℝ), (a : ℝ) < mu → ∀ sig, f a ≤ g mu sig) ∧
    (∀ (a : DenseSlopeIndex D) (mu : ℝ), mu < (a : ℝ) → ∀ sig, g mu sig ≤ f a) := by
  -- Pass dense monotonicity through each actual strict-side filter.
  have lower (a : DenseSlopeIndex D) (mu : ℝ) (ha : (a : ℝ) < mu) :
      ∀ sig, f a ≤ g mu sig := by
    intro sig
    cases sig with
    | minus =>
      let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] mu)).NeBot :=
        dense_slope_left_neBot D hdense mu
      apply ge_of_tendsto (hl mu)
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT ha)] with q hq
      exact hf (show a ≤ q from le_of_lt hq.1)
    | plus =>
      let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] mu)).NeBot :=
        dense_slope_right_neBot D hdense mu
      apply ge_of_tendsto (hr mu)
      filter_upwards [Filter.preimage_mem_comap (self_mem_nhdsWithin : Set.Ioi mu ∈ 𝓝[>] mu)] with q hq
      apply hf
      change (a : ℝ) ≤ (q : ℝ)
      exact le_of_lt (lt_trans ha hq)
  have upper (a : DenseSlopeIndex D) (mu : ℝ) (ha : mu < (a : ℝ)) :
      ∀ sig, g mu sig ≤ f a := by
    intro sig
    cases sig with
    | minus =>
      let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] mu)).NeBot :=
        dense_slope_left_neBot D hdense mu
      apply le_of_tendsto (hl mu)
      filter_upwards [Filter.preimage_mem_comap (self_mem_nhdsWithin : Set.Iio mu ∈ 𝓝[<] mu)] with q hq
      apply hf
      change (q : ℝ) ≤ (a : ℝ)
      exact le_of_lt (lt_trans hq ha)
    | plus =>
      let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] mu)).NeBot :=
        dense_slope_right_neBot D hdense mu
      apply le_of_tendsto (hr mu)
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsGT ha)] with q hq
      exact hf (show q ≤ a from le_of_lt hq.2)
  exact ⟨lower, upper⟩

/-- The strict dense-side limits in `foofifoo` are also limits along real slopes. -/
theorem dense_side_real_slope_limits (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f)
    (g : ℝ → BusemannSign → ℝ)
    (hl : ∀ l, Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] l))
      (𝓝 (g l .minus)))
    (hr : ∀ l, Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] l))
      (𝓝 (g l .plus)))
    (ho : ∀ mu lam, mu < lam →
      g mu .minus ≤ g mu .plus ∧ g mu .plus ≤ g lam .minus ∧
        g lam .minus ≤ g lam .plus)
    (lam : ℝ) (sig : BusemannSign) :
    Tendsto (fun mu => g mu sig) (𝓝[<] lam) (𝓝 (g lam .minus)) ∧
    Tendsto (fun mu => g mu sig) (𝓝[>] lam) (𝓝 (g lam .plus)) := by
  -- Identify the strict-side limits with their dense supremum and infimum.
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] lam)).NeBot :=
    dense_slope_left_neBot D hdense lam
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] lam)).NeBot :=
    dense_slope_right_neBot D hdense lam
  have heql := tendsto_nhds_unique (hl lam) (dense_slope_tendsto_left D hdense f hf lam)
  have heqr := tendsto_nhds_unique (hr lam) (dense_slope_tendsto_right D hdense f hf lam)
  obtain ⟨hneL, _, hneR, _⟩ := dense_slope_ranges_bounded D hdense f hf lam
  obtain ⟨lower, upper⟩ := dense_side_flank_bounds D hdense f hf g hl hr
  -- Squeeze between a fixed dense flank and the target side profile.
  constructor
  · apply tendsto_order.2
    constructor
    · intro l h
      rw [heql] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hla⟩ := exists_lt_of_lt_csSup hneL h
      filter_upwards [Ioo_mem_nhdsLT ha] with mu hmu
      exact hla.trans_le (lower a mu hmu.1 sig)
    · intro u h
      filter_upwards [(self_mem_nhdsWithin : Set.Iio lam ∈ 𝓝[<] lam)] with mu hmu
      have horder := ho mu lam hmu
      cases sig with
      | minus => exact lt_of_le_of_lt (horder.1.trans horder.2.1) h
      | plus => exact lt_of_le_of_lt horder.2.1 h
  · apply tendsto_order.2
    constructor
    · intro l h
      filter_upwards [(self_mem_nhdsWithin : Set.Ioi lam ∈ 𝓝[>] lam)] with mu hmu
      have horder := ho lam mu hmu
      cases sig with
      | minus => exact lt_of_lt_of_le h horder.2.1
      | plus => exact lt_of_lt_of_le h (horder.2.1.trans horder.2.2)
    · intro u h
      rw [heqr] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hau⟩ := exists_lt_of_csInf_lt hneR h
      filter_upwards [Ioo_mem_nhdsGT ha] with mu hmu
      exact (upper a mu hmu.2 sig).trans_lt hau

/-- The spatial increments and pinned readouts of `exists_dense_spatial_side_profiles`
converge from the two strict real-slope sides (`foofifoo`). -/
theorem spatial_profile_real_slope_limits (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hc : ∀ t x y : ℝ, x ≤ y → Monotone (fun q => c q ((t,x),(t,y))))
    (F : ℝ → ℝ → BusemannSign → C(ℝ, ℝ))
    (hlim : ∀ t lam sig x y, dense_signed_limit D c lam sig ((t,x),(t,y))
      (F t lam sig y - F t lam sig x))
    (horder : ∀ t x y mu lam, x ≤ y → mu < lam →
      (F t mu .minus y - F t mu .minus x ≤ F t mu .plus y - F t mu .plus x) ∧
      (F t mu .plus y - F t mu .plus x ≤ F t lam .minus y - F t lam .minus x) ∧
      (F t lam .minus y - F t lam .minus x ≤ F t lam .plus y - F t lam .plus x))
    (t x y lam : ℝ) (sig : BusemannSign) :
    Tendsto (fun mu => F t mu sig y - F t mu sig x) (𝓝[<] lam)
      (𝓝 (F t lam .minus y - F t lam .minus x)) ∧
    Tendsto (fun mu => F t mu sig y - F t mu sig x) (𝓝[>] lam)
      (𝓝 (F t lam .plus y - F t lam .plus x)) := by
  -- Apply the scalar squeeze in the increasing orientation.
  by_cases hxy : x ≤ y
  · exact dense_side_real_slope_limits D hdense _ (hc t x y hxy) (fun l s => F t l s y - F t l s x)
      (fun l => hlim t l .minus x y) (fun l => hlim t l .plus x y)
      (fun mu l h => horder t x y mu l hxy h) lam sig
  · -- Reverse the endpoints and negate both limits.
    have h := dense_side_real_slope_limits D hdense _ (hc t y x (le_of_not_ge hxy)) (fun l s => F t l s x - F t l s y)
      (fun l => hlim t l .minus y x) (fun l => hlim t l .plus y x)
      (fun mu l h => horder t y x mu l (le_of_not_ge hxy) h) lam sig
    constructor
    · simpa only [neg_sub] using h.1.neg
    · simpa only [neg_sub] using h.2.neg

/-- The anchored recovery representation transfers the strict spatial limits to
all space-time endpoints in `foofifoo` and `b:def2`. -/
theorem signed_real_slope_limits_of_anchored_recovery
    (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hc : ∀ t x y : ℝ, x ≤ y → Monotone (fun q => c q ((t,x),(t,y))))
    (hadd : ∀ (q : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c q (x,y) + c q (y,z) = c q (x,z))
    (F : ℝ → ℝ → BusemannSign → C(ℝ, ℝ))
    (hpin : ∀ t lam sig, F t lam sig 0 = 0)
    (hlim : ∀ t lam sig x y, dense_signed_limit D c lam sig ((t,x),(t,y))
      (F t lam sig y - F t lam sig x))
    (horder : ∀ t x y mu lam, x ≤ y → mu < lam →
      (F t mu .minus y - F t mu .minus x ≤ F t mu .plus y - F t mu .plus x) ∧
      (F t mu .plus y - F t mu .plus x ≤ F t lam .minus y - F t lam .minus x) ∧
      (F t lam .minus y - F t lam .minus x ≤ F t lam .plus y - F t lam .plus x))
    (z : GreensCDRP.NormalizedGreenFunction)
    (hK : ∀ r t y (hrt : r < t) w,
      0 ≤ GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩)
    (hsigned : ∀ mu sig r t y (hrt : r < t),
      Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ *
        Real.exp (F r mu sig w)) ∧
      0 < ∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r mu sig w))
    (hdenseInt : ∀ q r t y (hrt : r < t),
      Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ *
        Real.exp (c q ((r,0),(r,w)))))
    (b : ℝ → BusemannSign → ContinuousCocycle)
    (hrep : ∀ mu sig r s x t y (hrs : r < s) (hrt : r < t),
      b mu sig ((s,x),(t,y)) =
        Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r mu sig w)) -
        Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F r mu sig w)))
    (s x t y lam : ℝ) (sig : BusemannSign) :
    Tendsto (fun mu : ℝ => b mu sig ((s,x),(t,y))) (𝓝[<] lam)
      (𝓝 (b lam .minus ((s,x),(t,y)))) ∧
    Tendsto (fun mu : ℝ => b mu sig ((s,x),(t,y))) (𝓝[>] lam)
      (𝓝 (b lam .plus ((s,x),(t,y)))) := by
  -- Pick one earlier time and fixed dense flanks.
  let r := min s t - 1
  have hrs : r < s := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_left _ _)
  have hrt : r < t := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_right _ _)
  obtain ⟨a, haD, ha⟩ := hdense.exists_between (sub_lt_self lam zero_lt_one)
  obtain ⟨d, hdD, hd⟩ := hdense.exists_between (lt_add_one lam)
  let aD : DenseSlopeIndex D := ⟨a, haD⟩
  let dD : DenseSlopeIndex D := ⟨d, hdD⟩
  -- The dense cocycle reverses spatial increments.
  have hrev (q : DenseSlopeIndex D) (w : ℝ) :
      c q ((r,0),(r,w)) = -c q ((r,w),(r,0)) := by
    have hz := hadd q (r,0) (r,0) (r,0)
    have hh := hadd q (r,0) (r,w) (r,0)
    linarith only [hz, hh]
  -- Literal dense flank values bound the signed pinned profile on either half-line.
  have hbound (mu : ℝ) (hmua : a < mu) (hmud : mu < d) (w : ℝ) :
      F r mu sig w ≤ max (c aD ((r,0),(r,w))) (c dD ((r,0),(r,w))) := by
    by_cases hw : 0 ≤ w
    · obtain ⟨_, hu⟩ := dense_side_flank_bounds D hdense
        (fun q => c q ((r,0),(r,w))) (hc r 0 w hw)
        (fun l s => F r l s w - F r l s 0)
        (fun l => hlim r l .minus 0 w) (fun l => hlim r l .plus 0 w)
      have hh := hu dD mu hmud sig
      rw [hpin, sub_zero] at hh
      exact hh.trans (le_max_right _ _)
    · have hw' : w ≤ 0 := le_of_not_ge hw
      obtain ⟨hl, _⟩ := dense_side_flank_bounds D hdense
        (fun q => c q ((r,w),(r,0))) (hc r w 0 hw')
        (fun l s => F r l s 0 - F r l s w)
        (fun l => hlim r l .minus w 0) (fun l => hlim r l .plus w 0)
      have hh := hl aD mu hmua sig
      rw [hpin, zero_sub] at hh
      have hr := hrev aD w
      have hb : F r mu sig w ≤ c aD ((r,0),(r,w)) := by linarith only [hh, hr]
      exact hb.trans (le_max_left _ _)
  -- The pinned readout converges on both strict slope filters.
  have hp (w : ℝ) :
      Tendsto (fun mu => F r mu sig w) (𝓝[<] lam) (𝓝 (F r lam .minus w)) ∧
      Tendsto (fun mu => F r mu sig w) (𝓝[>] lam) (𝓝 (F r lam .plus w)) := by
    have hh := spatial_profile_real_slope_limits D hdense c hc F hlim horder r 0 w lam sig
    simpa only [hpin, sub_zero] using hh
  -- A common integrable majorant transfers either pointwise limit through the integral.
  have hint (u v : ℝ) (hru : r < u) (l : Filter ℝ) [l.IsCountablyGenerated]
      (side : BusemannSign)
      (hnear : ∀ᶠ mu in l, a < mu ∧ mu < d)
      (hpoint : ∀ w, Tendsto (fun mu => F r mu sig w) l (𝓝 (F r lam side w))) :
      Tendsto (fun mu => ∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,u,v), hru⟩ *
          Real.exp (F r mu sig w)) l
        (𝓝 (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,u,v), hru⟩ *
          Real.exp (F r lam side w))) := by
    let K : ℝ → ℝ := fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,u,v), hru⟩
    let G : ℝ → ℝ := fun w => K w * Real.exp (c aD ((r,0),(r,w))) +
      K w * Real.exp (c dD ((r,0),(r,w)))
    have hG : Integrable G := (hdenseInt aD r u v hru).add (hdenseInt dD r u v hru)
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall (fun mu => (hsigned mu sig r u v hru).1.aestronglyMeasurable)
    · filter_upwards [hnear] with mu hm
      filter_upwards with w
      have hk : 0 ≤ K w := hK r u v hru w
      have he : Real.exp (F r mu sig w) ≤
          max (Real.exp (c aD ((r,0),(r,w)))) (Real.exp (c dD ((r,0),(r,w)))) := by
        have hb := hbound mu hm.1 hm.2 w
        rcases le_total (c aD ((r,0),(r,w))) (c dD ((r,0),(r,w))) with h | h
        · rw [max_eq_right h] at hb
          exact (Real.exp_le_exp.mpr hb).trans (le_max_right _ _)
        · rw [max_eq_left h] at hb
          exact (Real.exp_le_exp.mpr hb).trans (le_max_left _ _)
      have hnonneg : 0 ≤ K w * Real.exp (F r mu sig w) :=
        mul_nonneg hk (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnonneg]
      change K w * Real.exp (F r mu sig w) ≤ G w
      dsimp only [G]
      have hmax : max (K w * Real.exp (c aD ((r,0),(r,w))))
          (K w * Real.exp (c dD ((r,0),(r,w)))) ≤
          K w * Real.exp (c aD ((r,0),(r,w))) +
            K w * Real.exp (c dD ((r,0),(r,w))) :=
        max_le (le_add_of_nonneg_right (mul_nonneg hk (Real.exp_pos _).le))
          (le_add_of_nonneg_left (mul_nonneg hk (Real.exp_pos _).le))
      have hmul := mul_le_mul_of_nonneg_left he hk
      rw [mul_max_of_nonneg _ _ hk] at hmul
      exact hmul.trans hmax

    · exact hG
    · filter_upwards with w
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (hpoint w))
  -- Positivity allows logarithms; subtracting them gives the cocycle limit.
  have hleft : ∀ᶠ mu in 𝓝[<] lam, a < mu ∧ mu < d := by
    filter_upwards [Ioo_mem_nhdsLT ha.2] with mu hm
    exact ⟨hm.1, lt_trans hm.2 hd.1⟩
  have hright : ∀ᶠ mu in 𝓝[>] lam, a < mu ∧ mu < d := by
    filter_upwards [Ioo_mem_nhdsGT hd.1] with mu hm
    exact ⟨lt_trans ha.2 hm.1, hm.2⟩
  constructor
  · have ht := hint t y hrt (𝓝[<] lam) .minus hleft (fun w => (hp w).1)
    have hs := hint s x hrs (𝓝[<] lam) .minus hleft (fun w => (hp w).1)
    have ht' := (Real.continuousAt_log (ne_of_gt (hsigned lam .minus r t y hrt).2)).tendsto.comp ht
    have hs' := (Real.continuousAt_log (ne_of_gt (hsigned lam .minus r s x hrs).2)).tendsto.comp hs
    have hh := ht'.sub hs'
    rw [← hrep lam _ r s x t y hrs hrt] at hh
    apply hh.congr'
    filter_upwards with mu
    exact (hrep mu sig r s x t y hrs hrt).symm
  · have ht := hint t y hrt (𝓝[>] lam) .plus hright (fun w => (hp w).2)
    have hs := hint s x hrs (𝓝[>] lam) .plus hright (fun w => (hp w).2)
    have ht' := (Real.continuousAt_log (ne_of_gt (hsigned lam .plus r t y hrt).2)).tendsto.comp ht
    have hs' := (Real.continuousAt_log (ne_of_gt (hsigned lam .plus r s x hrs).2)).tendsto.comp hs
    have hh := ht'.sub hs'
    rw [← hrep lam _ r s x t y hrs hrt] at hh
    apply hh.congr'
    filter_upwards with mu
    exact (hrep mu sig r s x t y hrs hrt).symm

end KPZErgodicity

end
