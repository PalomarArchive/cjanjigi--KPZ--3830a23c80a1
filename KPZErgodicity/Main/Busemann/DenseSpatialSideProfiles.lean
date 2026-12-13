module

public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped Topology

/-- For `foofifoo`, the strict left dense-slope filter is nontrivial. -/
theorem dense_slope_left_neBot (D : Set ℝ) (hdense : Dense D) (lam : ℝ) :
    (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)).NeBot := by
  -- Every left neighborhood contains a nonempty open interval and hence a dense slope.
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨a, ha, has⟩ := (nhdsLT_basis lam).mem_iff.mp hs
  obtain ⟨z, hzD, hz⟩ := hdense.exists_between ha
  exact ⟨⟨z, hzD⟩, has hz⟩

/-- For `foofifoo`, the strict right dense-slope filter is nontrivial. -/
theorem dense_slope_right_neBot (D : Set ℝ) (hdense : Dense D) (lam : ℝ) :
    (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)).NeBot := by
  -- Every right neighborhood contains a nonempty open interval and hence a dense slope.
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨a, ha, has⟩ := (nhdsGT_basis lam).mem_iff.mp hs
  obtain ⟨z, hzD, hz⟩ := hdense.exists_between ha
  exact ⟨⟨z, hzD⟩, has hz⟩

/-- The dense flanks bound the strict-slope ranges in `foofifoo`. -/
theorem dense_slope_ranges_bounded (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f) (lam : ℝ) :
    (Set.image f {mu : DenseSlopeIndex D | (mu : ℝ) < lam}).Nonempty ∧
    BddAbove (Set.image f {mu : DenseSlopeIndex D | (mu : ℝ) < lam}) ∧
    (Set.image f {mu : DenseSlopeIndex D | lam < (mu : ℝ)}).Nonempty ∧
    BddBelow (Set.image f {mu : DenseSlopeIndex D | lam < (mu : ℝ)}) := by
  -- Choose one dense slope strictly on each side of the target slope.
  obtain ⟨a, haD, ha⟩ := hdense.exists_between (sub_lt_self lam zero_lt_one)
  obtain ⟨b, hbD, hb⟩ := hdense.exists_between (lt_add_one lam)
  let aD : DenseSlopeIndex D := ⟨a, haD⟩
  let bD : DenseSlopeIndex D := ⟨b, hbD⟩
  -- Monotonicity bounds either strict range by the opposite flank.
  refine ⟨⟨f aD, ⟨aD, ha.2, rfl⟩⟩, ⟨f bD, ?_⟩,
    ⟨f bD, ⟨bD, hb.1, rfl⟩⟩, ⟨f aD, ?_⟩⟩
  · rintro _ ⟨mu, hmu, rfl⟩
    apply hf
    change (mu : ℝ) ≤ b
    exact le_of_lt (lt_trans hmu hb.1)
  · rintro _ ⟨mu, hmu, rfl⟩
    apply hf
    change a ≤ (mu : ℝ)
    exact le_of_lt (lt_trans ha.2 hmu)

/-- The left dense-slope limit is the supremum of strict-left values in `foofifoo`. -/
theorem dense_slope_tendsto_left (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f) (lam : ℝ) :
    Tendsto f (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam))
      (𝓝 (sSup (Set.image f {mu : DenseSlopeIndex D | (mu : ℝ) < lam}))) := by
  -- The opposite dense flank bounds the strict-left values.
  obtain ⟨hne, hbdd, _, _⟩ := dense_slope_ranges_bounded D hdense f hf lam
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- Approximate the supremum by a value at a strict-left dense slope.
    obtain ⟨v, ⟨a, ha, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hl
    filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT ha)] with mu hmu
    exact hv.trans_le (hf (show a ≤ mu from le_of_lt hmu.1))
  · -- Every strict-left value lies below the supremum.
    filter_upwards [Filter.preimage_mem_comap (self_mem_nhdsWithin :
        Set.Iio lam ∈ 𝓝[<] lam)] with mu hmu
    exact lt_of_le_of_lt (le_csSup hbdd ⟨mu, hmu, rfl⟩) hu

/-- The right dense-slope limit is the infimum of strict-right values in `foofifoo`. -/
theorem dense_slope_tendsto_right (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f) (lam : ℝ) :
    Tendsto f (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam))
      (𝓝 (sInf (Set.image f {mu : DenseSlopeIndex D | lam < (mu : ℝ)}))) := by
  -- The opposite dense flank bounds the strict-right values.
  obtain ⟨_, _, hne, hbdd⟩ := dense_slope_ranges_bounded D hdense f hf lam
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- Every strict-right value lies above the infimum.
    filter_upwards [Filter.preimage_mem_comap (self_mem_nhdsWithin :
        Set.Ioi lam ∈ 𝓝[>] lam)] with mu hmu
    exact lt_of_lt_of_le hl (csInf_le hbdd ⟨mu, hmu, rfl⟩)
  · -- Approximate the infimum by a value at a strict-right dense slope.
    obtain ⟨v, ⟨a, ha, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne hu
    filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsGT ha)] with mu hmu
    exact (hf (show mu ≤ a from le_of_lt hmu.2)).trans_lt hv

/-- The same-time increments in `foofifoo` have both dense signed limits. -/
theorem dense_spatial_increment_limit (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t, x), (t, y))))
    (hrev : ∀ (mu : DenseSlopeIndex D) (t x y : ℝ),
      c mu ((t, x), (t, y)) = -c mu ((t, y), (t, x)))
    (t x y lam : ℝ) (sig : BusemannSign) :
    ∃ v, dense_signed_limit D c lam sig ((t, x), (t, y)) v := by
  -- In increasing orientation use the supremum or infimum limit.
  by_cases hxy : x ≤ y
  · cases sig with
    | minus =>
      exact ⟨_, dense_slope_tendsto_left D hdense _ (horder t x y hxy) lam⟩
    | plus =>
      exact ⟨_, dense_slope_tendsto_right D hdense _ (horder t x y hxy) lam⟩
  · -- Reverse orientation by antisymmetry and negate the limit.
    have hyx : y ≤ x := le_of_not_ge hxy
    cases sig with
    | minus =>
      have h := (dense_slope_tendsto_left D hdense _ (horder t y x hyx) lam).neg
      refine ⟨-sSup (Set.image (fun mu => c mu ((t, y), (t, x))) {mu : DenseSlopeIndex D | (mu : ℝ) < lam}), ?_⟩
      simpa only [dense_signed_limit, ← hrev] using h
    | plus =>
      have h := (dense_slope_tendsto_right D hdense _ (horder t y x hyx) lam).neg
      refine ⟨-sInf (Set.image (fun mu => c mu ((t, y), (t, x))) {mu : DenseSlopeIndex D | lam < (mu : ℝ)}), ?_⟩
      simpa only [dense_signed_limit, ← hrev] using h

private theorem spatial_profile_of_filter (D : Set ℝ)
    (c : DenseSlopeIndex D → ContinuousCocycle) (t : ℝ)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ),
      c mu ((t,x),(t,y)) + c mu ((t,y),(t,z)) = c mu ((t,x),(t,z)))
    (horder : ∀ x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (l : Filter (DenseSlopeIndex D)) [NeBot l]
    (hlim : ∀ x y : ℝ, ∃ v, Tendsto (fun mu => c mu ((t,x),(t,y))) l (𝓝 v))
    (a b : DenseSlopeIndex D) (hab : ∀ᶠ mu in l, a ≤ mu ∧ mu ≤ b) :
    ∃ F : C(ℝ, ℝ), F 0 = 0 ∧
      ∀ x y, Tendsto (fun mu => c mu ((t,x),(t,y))) l (𝓝 (F y - F x)) := by
  classical
  -- Cocycle addition gives zero diagonals and antisymmetry.
  have hdiag (mu : DenseSlopeIndex D) (x : ℝ) : c mu ((t,x),(t,x)) = 0 := by
    have h := hadd mu x x x
    linarith
  have hrev (mu : DenseSlopeIndex D) (x y : ℝ) :
      c mu ((t,x),(t,y)) = -c mu ((t,y),(t,x)) := by
    have h := hadd mu x y x
    rw [hdiag] at h
    linarith
  -- Choose the pointwise limits of increments pinned at zero.
  choose F hF using fun y => hlim 0 y
  have hpin : F 0 = 0 := by
    apply tendsto_nhds_unique (hF 0)
    simpa only [hdiag] using (tendsto_const_nhds : Tendsto (fun _ : DenseSlopeIndex D => (0 : ℝ)) l (𝓝 0))
  have hinc (x y : ℝ) :
      Tendsto (fun mu => c mu ((t,x),(t,y))) l (𝓝 (F y - F x)) := by
    -- Subtract pinned limits and use the additive identity.
    have h := (hF y).sub (hF x)
    apply h.congr'
    filter_upwards with mu
    have ha := hadd mu 0 x y
    linarith
  have hbounds (x y : ℝ) (hxy : x ≤ y) :
      c a ((t,x),(t,y)) ≤ F y - F x ∧ F y - F x ≤ c b ((t,x),(t,y)) := by
    -- Pass the flank inequalities through the same nontrivial filter.
    constructor
    · apply ge_of_tendsto (hinc x y)
      filter_upwards [hab] with mu hmu
      exact horder x y hxy hmu.1
    · apply le_of_tendsto (hinc x y)
      filter_upwards [hab] with mu hmu
      exact horder x y hxy hmu.2
  have habs (x y : ℝ) : |F y - F x| ≤
      max |c a ((t,x),(t,y))| |c b ((t,x),(t,y))| := by
    -- For reversed endpoints use antisymmetry before applying the flank bounds.
    by_cases hxy : x ≤ y
    · obtain ⟨hl, hu⟩ := hbounds x y hxy
      have ha := abs_le.mp (le_max_left |c a ((t,x),(t,y))| |c b ((t,x),(t,y))|)
      have hb := abs_le.mp (le_max_right |c a ((t,x),(t,y))| |c b ((t,x),(t,y))|)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := hbounds y x (le_of_not_ge hxy)
      rw [hrev a y x] at hl
      rw [hrev b y x] at hu
      have ha := abs_le.mp (le_max_left |c a ((t,x),(t,y))| |c b ((t,x),(t,y))|)
      have hb := abs_le.mp (le_max_right |c a ((t,x),(t,y))| |c b ((t,x),(t,y))|)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcont : Continuous F := by
    -- Both continuous flank increments tend to zero on the diagonal.
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (g := fun y => max |c a ((t,x),(t,y))| |c b ((t,x),(t,y))|)
      (fun y => norm_nonneg _) (fun y => by simpa only [Real.norm_eq_abs] using habs x y)
    have ha : Continuous (fun y : ℝ => c a ((t,x),(t,y))) := by fun_prop
    have hb : Continuous (fun y : ℝ => c b ((t,x),(t,y))) := by fun_prop
    have h := (ha.abs.max hb.abs).continuousAt.tendsto (x := x)
    simpa only [hdiag, abs_zero, max_self] using h
  exact ⟨⟨F, hcont⟩, hpin, hinc⟩

/-- In `foofifoo`, each signed same-time dense limit is a pinned continuous profile. -/
theorem exists_dense_spatial_side_profile (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (t lam : ℝ) (sig : BusemannSign) :
    ∃ F : C(ℝ, ℝ), F 0 = 0 ∧ ∀ x y,
      dense_signed_limit D c lam sig ((t,x),(t,y)) (F y - F x) := by
  -- Extract antisymmetry from the additive cocycle identity.
  have hrev (mu : DenseSlopeIndex D) (t x y : ℝ) :
      c mu ((t,x),(t,y)) = -c mu ((t,y),(t,x)) := by
    have h₀ := hadd mu (t,x) (t,x) (t,x)
    have h₁ := hadd mu (t,x) (t,y) (t,x)
    linarith
  -- Fix slopes on both sides, which eventually bound either side filter.
  obtain ⟨a, haD, ha⟩ := hdense.exists_between (sub_lt_self lam zero_lt_one)
  obtain ⟨b, hbD, hb⟩ := hdense.exists_between (lt_add_one lam)
  let aD : DenseSlopeIndex D := ⟨a, haD⟩
  let bD : DenseSlopeIndex D := ⟨b, hbD⟩
  cases sig with
  | minus =>
    let _ : (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)).NeBot :=
      dense_slope_left_neBot D hdense lam
    have hab : ∀ᶠ mu in comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam),
        aD ≤ mu ∧ mu ≤ bD := by
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT ha.2)] with mu hmu
      change a ≤ (mu : ℝ) ∧ (mu : ℝ) ≤ b
      exact ⟨le_of_lt hmu.1, le_of_lt (lt_trans hmu.2 hb.1)⟩
    apply spatial_profile_of_filter D c t (fun mu x y z => hadd mu (t,x) (t,y) (t,z))
      (horder t) _ (fun x y => dense_spatial_increment_limit D hdense c horder hrev t x y lam .minus)
      aD bD hab
  | plus =>
    let _ : (comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)).NeBot :=
      dense_slope_right_neBot D hdense lam
    have hab : ∀ᶠ mu in comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam),
        aD ≤ mu ∧ mu ≤ bD := by
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsGT hb.1)] with mu hmu
      change a ≤ (mu : ℝ) ∧ (mu : ℝ) ≤ b
      exact ⟨le_of_lt (lt_trans ha.2 hmu.1), le_of_lt hmu.2⟩
    apply spatial_profile_of_filter D c t (fun mu x y z => hadd mu (t,x) (t,y) (t,z))
      (horder t) _ (fun x y => dense_spatial_increment_limit D hdense c horder hrev t x y lam .plus)
      aD bD hab

private theorem dense_slope_limit_order (D : Set ℝ) (hdense : Dense D)
    (f : DenseSlopeIndex D → ℝ) (hf : Monotone f) (mu lam : ℝ) (hml : mu < lam)
    (ml mp ll lp : ℝ)
    (hmlim : Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] mu)) (𝓝 ml))
    (hmpim : Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] mu)) (𝓝 mp))
    (hllim : Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] lam)) (𝓝 ll))
    (hplim : Tendsto f (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] lam)) (𝓝 lp)) :
    ml ≤ mp ∧ mp ≤ ll ∧ ll ≤ lp := by
  -- Identify each limit with its strict-side supremum or infimum.
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] mu)).NeBot :=
    dense_slope_left_neBot D hdense mu
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] mu)).NeBot :=
    dense_slope_right_neBot D hdense mu
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[<] lam)).NeBot :=
    dense_slope_left_neBot D hdense lam
  let _ : (comap (fun q : DenseSlopeIndex D => (q : ℝ)) (𝓝[>] lam)).NeBot :=
    dense_slope_right_neBot D hdense lam
  have hml' := tendsto_nhds_unique hmlim (dense_slope_tendsto_left D hdense f hf mu)
  have hmp' := tendsto_nhds_unique hmpim (dense_slope_tendsto_right D hdense f hf mu)
  have hll' := tendsto_nhds_unique hllim (dense_slope_tendsto_left D hdense f hf lam)
  have hlp' := tendsto_nhds_unique hplim (dense_slope_tendsto_right D hdense f hf lam)
  rw [hml', hmp', hll', hlp']
  -- A strict-left value is below every strict-right value at the same slope.
  have hside (r : ℝ) :
      sSup (Set.image f {q : DenseSlopeIndex D | (q : ℝ) < r}) ≤
      sInf (Set.image f {q : DenseSlopeIndex D | r < (q : ℝ)}) := by
    obtain ⟨hl, _, hr, _⟩ := dense_slope_ranges_bounded D hdense f hf r
    apply csSup_le hl
    rintro _ ⟨q, hq, rfl⟩
    apply le_csInf hr
    rintro _ ⟨p, hp, rfl⟩
    apply hf
    change (q : ℝ) ≤ (p : ℝ)
    exact le_of_lt (lt_trans hq hp)
  refine ⟨hside mu, ?_, hside lam⟩
  -- A dense intermediate slope bounds the two limits in the desired order.
  obtain ⟨z, hzD, hz⟩ := hdense.exists_between hml
  let zD : DenseSlopeIndex D := ⟨z, hzD⟩
  obtain ⟨_, _, _, hbmu⟩ := dense_slope_ranges_bounded D hdense f hf mu
  obtain ⟨_, hblam, _, _⟩ := dense_slope_ranges_bounded D hdense f hf lam
  exact (csInf_le hbmu ⟨zD, hz.1, rfl⟩).trans (le_csSup hblam ⟨zD, hz.2, rfl⟩)

/-- The spatial part of `foofifoo` has pinned continuous signed profiles with ordered increments. -/
theorem exists_dense_spatial_side_profiles (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y)))) :
    ∃ F : ℝ → ℝ → BusemannSign → C(ℝ, ℝ),
      (∀ t lam sig, F t lam sig 0 = 0) ∧
      (∀ t lam sig x y, dense_signed_limit D c lam sig ((t,x),(t,y))
        (F t lam sig y - F t lam sig x)) ∧
      ∀ t x y mu lam, x ≤ y → mu < lam →
        (F t mu .minus y - F t mu .minus x ≤ F t mu .plus y - F t mu .plus x) ∧
        (F t mu .plus y - F t mu .plus x ≤ F t lam .minus y - F t lam .minus x) ∧
        (F t lam .minus y - F t lam .minus x ≤ F t lam .plus y - F t lam .plus x) ∧
        (F t mu .plus x - F t mu .plus y ≤ F t mu .minus x - F t mu .minus y) ∧
        (F t lam .minus x - F t lam .minus y ≤ F t mu .plus x - F t mu .plus y) ∧
        (F t lam .plus x - F t lam .plus y ≤ F t lam .minus x - F t lam .minus y) := by
  classical
  -- Select the continuous pinned profile at each time, slope and sign.
  choose F hpin hlim using fun t lam sig =>
    exists_dense_spatial_side_profile D hdense c hadd horder t lam sig
  refine ⟨F, hpin, hlim, ?_⟩
  intro t x y mu lam hxy hml
  -- The scalar side-limit comparison applies to these profile increments.
  have h := dense_slope_limit_order D hdense (fun q => c q ((t,x),(t,y)))
    (horder t x y hxy) mu lam hml _ _ _ _
    (hlim t mu .minus x y) (hlim t mu .plus x y)
    (hlim t lam .minus x y) (hlim t lam .plus x y)
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨h₁, h₂, h₃, by linarith, by linarith, by linarith⟩

end KPZErgodicity

end
