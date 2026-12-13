module

public import PathLaws.Cadlag.PathsAux

@[expose] public section

/-! # Rational monotone extension for H `eqn:KPZHdef` and `eqn:KHbig_mont`. -/

namespace PathLaws.Cadlag
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-- Rational right neighborhoods admit rational approximating sequences,
as used in H `eqn:KPZHdef`. -/
theorem rationalAbove_sequence (l : ℝ) :
    ∃ u : ℕ → ℚ, Tendsto u atTop (rationalAbove l) := by
  obtain ⟨u, _, hu, ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) l
  refine ⟨u, tendsto_comap_iff.mpr ?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall hu⟩

/-- Monotone rational scalar values have a right limit, the scalar step
in H `eqn:KPZHdef`. -/
theorem exists_ratAbove_limit (g : ℚ → ℝ) (hg : Monotone g) (l : ℝ) :
    ∃ c : ℝ, Tendsto g (rationalAbove l) (𝓝 c) := by
  let s : Set ℝ := g '' {q : ℚ | l < (q : ℝ)}
  obtain ⟨a, ha⟩ := exists_rat_lt l
  obtain ⟨b, hb⟩ := exists_rat_gt l
  have hs : s.Nonempty := ⟨g b, b, hb, rfl⟩
  have hbd : BddBelow s := by
    refine ⟨g a, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hg (Rat.cast_le.mp (ha.trans hq).le)
  refine ⟨sInf s, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro z hz
    apply eventually_comap.mpr
    filter_upwards [self_mem_nhdsWithin] with x hx q hqx
    have hq : l < (q : ℝ) := hqx ▸ hx
    exact hz.trans_le (csInf_le hbd ⟨q, hq, rfl⟩)
  · intro z hz
    obtain ⟨v, hv, hvz⟩ := exists_lt_of_csInf_lt hs hz
    obtain ⟨q, hq, rfl⟩ := hv
    apply eventually_comap.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq)] with x hx r hrx
    have hrq : r ≤ q := Rat.cast_le.mp (hrx ▸ hx).le
    exact (hg hrq).trans_lt hvz


/-- Continuous locally uniform right profile limits for H `eqn:KPZHdef`. -/
theorem exists_ratAbove_profile (f : ℚ → C(ℝ, ℝ))
    (hpin : pinned_profiles f) (hmono : monotone_increments f) (l : ℝ) :
    ∃ F : C(ℝ, ℝ), Tendsto f (rationalAbove l) (𝓝 F) ∧ F 0 = 0 ∧
      (∀ a : ℚ, (a : ℝ) < l → increment_le (f a) F) ∧
      (∀ b : ℚ, l < (b : ℝ) → increment_le F (f b)) := by
  classical
  obtain ⟨u, hu⟩ := rationalAbove_sequence l
  have : (rationalAbove l).NeBot := hu.neBot
  have hex (x : ℝ) : ∃ c, Tendsto (fun q => f q x) (rationalAbove l) (𝓝 c) := by
    rcases le_total 0 x with hx | hx
    · apply exists_ratAbove_limit
      intro p q hpq
      have h := hmono p q hpq 0 x hx
      rw [hpin p, hpin q] at h
      linarith only [h]
    · obtain ⟨c, hc⟩ := exists_ratAbove_limit (fun q => -f q x) (by
        intro p q hpq
        have h := hmono p q hpq x 0 hx
        rw [hpin p, hpin q] at h
        linarith only [h]) l
      exact ⟨-c, by simpa only [neg_neg] using hc.neg⟩
  choose g hg using hex
  have hpos : ∀ᶠ q : ℚ in rationalAbove l, l < (q : ℝ) :=
    by
      apply eventually_comap.mpr
      filter_upwards [self_mem_nhdsWithin] with x hx q hqx
      exact hqx ▸ hx
  have hbefore (b : ℚ) (hb : l < (b : ℝ)) :
      ∀ᶠ q in rationalAbove l, q ≤ b := by
    apply eventually_comap.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with x hx q hqx
    exact Rat.cast_le.mp (hqx ▸ hx).le
  have hafter (a : ℚ) (ha : (a : ℝ) < l) :
      ∀ᶠ q in rationalAbove l, a ≤ q := by
    apply eventually_comap.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with x hx q hqx
    exact Rat.cast_le.mp (hqx ▸ hx).le
  have hg0 : g 0 = 0 := by
    have hc : Tendsto (fun q : ℚ => f q 0) (rationalAbove l) (𝓝 0) := by
      have heq : (fun q : ℚ => f q 0) = fun _ => (0 : ℝ) := funext hpin
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hg 0) hc
  -- The outer rational profiles give a common local modulus, inherited by the limit.
  obtain ⟨a, ha⟩ := exists_rat_lt l
  obtain ⟨b, hb⟩ := exists_rat_gt l
  have hab : a ≤ b := Rat.cast_le.mp (ha.trans hb).le
  have hcont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := exists_common_local_modulus_provider f hmono a b hab
      (Icc (x - 1) (x + 1)) isCompact_Icc (ε / 2) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro y hy
    have hy1 : dist y x < 1 := hy.trans_le (min_le_right _ _)
    have hyK : y ∈ Icc (x - 1) (x + 1) := by
      rw [Real.dist_eq, abs_lt] at hy1
      constructor <;> linarith
    have hxK : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
    have hdist : dist (g y) (g x) ≤ ε / 2 := by
      apply le_of_tendsto ((hg y).dist (hg x))
      filter_upwards [hafter a ha, hbefore b hb] with q hqa hqb
      exact (hmod q hqa hqb y hyK x hxK (hy.trans_le (min_le_left _ _))).le
    exact hdist.trans_lt (half_lt_self hε)
  let F : C(ℝ, ℝ) := ⟨g, hcont⟩
  have hlow (a : ℚ) (ha : (a : ℝ) < l) : increment_le (f a) F := by
    intro x y hxy
    apply ge_of_tendsto ((hg y).sub (hg x))
    filter_upwards [hafter a ha] with q haq
    exact hmono a q haq x y hxy
  have hupp (b : ℚ) (hb : l < (b : ℝ)) : increment_le F (f b) := by
    intro x y hxy
    apply le_of_tendsto ((hg y).sub (hg x))
    filter_upwards [hbefore b hb] with q hqb
    exact hmono q b hqb x y hxy
  -- The full-window increment gap controls the uniform error on every compact set.
  refine ⟨F, ?_, hg0, hlow, hupp⟩
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨A, hA⟩ := hK.bddBelow
  obtain ⟨B, hB⟩ := hK.bddAbove
  let A' := min A 0
  let B' := max B 0
  have hgap : Tendsto (fun q => (f q B' - f q A') - (F B' - F A'))
      (rationalAbove l) (𝓝 0) := by
    simpa only [F, ContinuousMap.coe_mk, sub_self] using ((hg B').sub (hg A')).sub_const (g B' - g A')
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hpos, hgap.eventually (Iio_mem_nhds hε)] with q hq hqε x hx
  exact (dist_le_increment_gap_provider F (f q) hg0 (hpin q) (hupp q hq)
    A' B' x (min_le_right _ _) (le_max_right _ _)
    ⟨(min_le_left _ _).trans (hA hx), (hB hx).trans (le_max_left _ _)⟩).trans_lt hqε


/-- Continuous locally uniform left profile limits for H `eqn:KPZHdef`. -/
theorem exists_ratBelow_profile (f : ℚ → C(ℝ, ℝ))
    (hpin : pinned_profiles f) (hmono : monotone_increments f) (l : ℝ) :
    ∃ F : C(ℝ, ℝ), Tendsto f (rationalBelow l) (𝓝 F) ∧ F 0 = 0 ∧
      (∀ a : ℚ, (a : ℝ) < l → increment_le (f a) F) ∧
      (∀ b : ℚ, l < (b : ℝ) → increment_le F (f b)) := by
  let g : ℚ → C(ℝ, ℝ) := fun q => -f (-q)
  have hgp : pinned_profiles g := by
    intro q
    change -f (-q) 0 = 0
    rw [hpin, neg_zero]
  have hgm : monotone_increments g := by
    intro p q hpq x y hxy
    have h := hmono (-q) (-p) (neg_le_neg hpq) x y hxy
    change -f (-p) y - -f (-p) x ≤ -f (-q) y - -f (-q) x
    linarith only [h]
  obtain ⟨G, hG, hG0, hlo, hhi⟩ := exists_ratAbove_profile g hgp hgm (-l)
  have hc : Tendsto ((↑) : ℚ → ℝ) (rationalBelow l) (𝓝[<] l) := tendsto_comap
  have hn : Tendsto (fun q : ℚ => -q) (rationalBelow l) (rationalAbove (-l)) := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def, Rat.cast_neg]
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hc.mono_right nhdsWithin_le_nhds).neg, ?_⟩
    filter_upwards [hc.eventually self_mem_nhdsWithin] with q hq
    exact neg_lt_neg hq
  refine ⟨-G, ?_, ?_, ?_, ?_⟩
  · simpa only [g, neg_neg, Function.comp_def] using (hG.comp hn).neg
  · change -G 0 = 0
    rw [hG0, neg_zero]
  · intro a ha x y hxy
    have h := hhi (-a) (by simpa only [Rat.cast_neg, neg_lt_neg_iff] using ha) x y hxy
    change G y - G x ≤ -f (- -a) y - -f (- -a) x at h
    simp only [neg_neg] at h
    change f a y - f a x ≤ -G y - -G x
    linarith only [h]
  · intro b hb x y hxy
    have h := hlo (-b) (by simpa only [Rat.cast_neg, neg_lt_neg_iff] using hb) x y hxy
    change -f (- -b) y - -f (- -b) x ≤ G y - G x at h
    simp only [neg_neg] at h
    change -G y - -G x ≤ f b y - f b x
    linarith only [h]


/-- Rational left neighborhoods are nontrivial, as used in H `eqn:KPZHdef`. -/
theorem rationalBelow_neBot (l : ℝ) : (rationalBelow l).NeBot := by
  obtain ⟨u, _, hu, ht⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) l
  have h : Tendsto u atTop (rationalBelow l) := tendsto_comap_iff.mpr
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall hu⟩)
  exact h.neBot

/-- Rational upper sandwiches transfer a scalar right limit to real parameters,
as in H `eqn:KHbig_mont`. -/
theorem tendsto_right_of_rat_sandwich (g : ℚ → ℝ) (R : ℝ → ℝ) (l c : ℝ)
    (hg : Tendsto g (rationalAbove l) (𝓝 c))
    (hb : ∀ (α : ℝ) (q : ℚ), l < α → α < (q : ℝ) → c ≤ R α ∧ R α ≤ g q) :
    Tendsto R (𝓝[>] l) (𝓝 c) := by
  obtain ⟨u, hu⟩ := rationalAbove_sequence l
  have : (rationalAbove l).NeBot := hu.neBot
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with α hα
    obtain ⟨q, hq⟩ := exists_rat_gt α
    exact hz.trans_le (hb α q hα hq).1
  · intro z hz
    have hp : ∀ᶠ q : ℚ in rationalAbove l, l < (q : ℝ) := by
      apply eventually_comap.mpr
      filter_upwards [self_mem_nhdsWithin] with x hx q hqx
      exact hqx ▸ hx
    obtain ⟨q, hq, hqz⟩ := (hp.and (hg.eventually (Iio_mem_nhds hz))).exists
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq)] with α hα hαq
    exact (hb α q hα hαq).2.trans_lt hqz

/-- Rational lower sandwiches transfer a scalar left limit to real parameters,
as in H `eqn:KHbig_mont`. -/
theorem tendsto_left_of_rat_sandwich (g : ℚ → ℝ) (R : ℝ → ℝ) (l c : ℝ)
    (hg : Tendsto g (rationalBelow l) (𝓝 c))
    (hb : ∀ (α : ℝ) (q : ℚ), (q : ℝ) < α → α < l → g q ≤ R α ∧ R α ≤ c) :
    Tendsto R (𝓝[<] l) (𝓝 c) := by
  have := rationalBelow_neBot l
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hp : ∀ᶠ q : ℚ in rationalBelow l, (q : ℝ) < l := by
      apply eventually_comap.mpr
      filter_upwards [self_mem_nhdsWithin] with x hx q hqx
      exact hqx ▸ hx
    obtain ⟨q, hq, hqz⟩ := (hp.and (hg.eventually (Ioi_mem_nhds hz))).exists
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq)] with α hα hqα
    exact hqz.trans_le (hb α q hqα hα).1
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with α hα
    obtain ⟨q, hq⟩ := exists_rat_lt α
    exact (hb α q hq hα).2.trans_lt hz



/-- The unique locally uniform rational extension in H `eqn:KPZHdef`,
with pinning, increment order and the left-limit sandwich (KH-E22). -/
theorem existsUnique_cadlag_extension_provider (f : ℚ → C(ℝ, ℝ))
    (hpin : pinned_profiles f) (hmono : monotone_increments f) :
    ∃! F : CadlagPath C(ℝ, ℝ),
      (∀ l : ℝ, Tendsto f (rationalAbove l) (𝓝 (F.1 l))) ∧
      pinned_profiles F.1 ∧ monotone_increments F.1 ∧
      (∀ (l : ℝ) (a b : ℚ), (a : ℝ) < l → l < (b : ℝ) →
        increment_le (f a) (F.1 l) ∧ increment_le (F.1 l) (f b)) ∧
      (∀ l : ℝ, ∃ L : C(ℝ, ℝ), L 0 = 0 ∧
        Tendsto f (rationalBelow l) (𝓝 L) ∧
        Tendsto F.1 (𝓝[<] l) (𝓝 L) ∧
        increment_le L (F.1 l) ∧
        ∀ q : ℚ, (q : ℝ) = l →
          increment_le L (f q) ∧ increment_le (f q) (F.1 l)) := by
  classical
  -- Construct both continuous one-sided profiles at every real drift.
  choose R hR hRp hRl hRh using exists_ratAbove_profile f hpin hmono
  choose L hL hLp hLl hLh using exists_ratBelow_profile f hpin hmono
  have hRe (l x : ℝ) : Tendsto (fun q => f q x) (rationalAbove l) (𝓝 (R l x)) :=
    ((continuous_eval_const x).tendsto (R l)).comp (hR l)
  have hLe (l x : ℝ) : Tendsto (fun q => f q x) (rationalBelow l) (𝓝 (L l x)) :=
    ((continuous_eval_const x).tendsto (L l)).comp (hL l)
  have hpos (l : ℝ) : ∀ᶠ q : ℚ in rationalAbove l, l < (q : ℝ) := by
    apply eventually_comap.mpr
    filter_upwards [self_mem_nhdsWithin] with x hx q hqx
    exact hqx ▸ hx
  have hneg (l : ℝ) : ∀ᶠ q : ℚ in rationalBelow l, (q : ℝ) < l := by
    apply eventually_comap.mpr
    filter_upwards [self_mem_nhdsWithin] with x hx q hqx
    exact hqx ▸ hx
  -- At rational drifts retain the original profile between the two limits.
  have hRlo (l : ℝ) (q : ℚ) (hq : (q : ℝ) ≤ l) : increment_le (f q) (R l) := by
    obtain ⟨u, hu⟩ := rationalAbove_sequence l
    have := hu.neBot
    intro x y hxy
    apply ge_of_tendsto ((hRe l y).sub (hRe l x))
    filter_upwards [hpos l] with p hp
    exact hmono q p (Rat.cast_le.mp (hq.trans hp.le)) x y hxy
  have hLhi (l : ℝ) (q : ℚ) (hq : l ≤ (q : ℝ)) : increment_le (L l) (f q) := by
    have := rationalBelow_neBot l
    intro x y hxy
    apply le_of_tendsto ((hLe l y).sub (hLe l x))
    filter_upwards [hneg l] with p hp
    exact hmono p q (Rat.cast_le.mp (hp.le.trans hq)) x y hxy
  have hRL (l : ℝ) : increment_le (L l) (R l) := by
    have := rationalBelow_neBot l
    intro x y hxy
    apply le_of_tendsto ((hLe l y).sub (hLe l x))
    filter_upwards [hneg l] with q hq
    exact hRl l q hq x y hxy
  -- A rational drift between two real drifts transfers increment order.
  have hRm : monotone_increments R := by
    intro i j hij x y hxy
    rcases hij.eq_or_lt with rfl | hij
    · exact le_refl _
    · obtain ⟨q, hiq, hqj⟩ := exists_rat_btwn hij
      exact (hRh i q hiq x y hxy).trans (hRl j q hqj x y hxy)
  have hRleft (α l : ℝ) (hαl : α < l) : increment_le (R α) (L l) := by
    obtain ⟨q, hαq, hql⟩ := exists_rat_btwn hαl
    intro x y hxy
    exact (hRh α q hαq x y hxy).trans (hLl l q hql x y hxy)
  -- Rational sandwiches give the scalar limits of every spatial increment.
  have hrightInc (l x y : ℝ) (hxy : x ≤ y) :
      Tendsto (fun α => R α y - R α x) (𝓝[>] l) (𝓝 (R l y - R l x)) := by
    apply tendsto_right_of_rat_sandwich (fun q => f q y - f q x)
      (fun α => R α y - R α x) l _ ((hRe l y).sub (hRe l x))
    intro α q hlα hαq
    exact ⟨hRm l α hlα.le x y hxy, hRh α q hαq x y hxy⟩
  have hleftInc (l x y : ℝ) (hxy : x ≤ y) :
      Tendsto (fun α => R α y - R α x) (𝓝[<] l) (𝓝 (L l y - L l x)) := by
    apply tendsto_left_of_rat_sandwich (fun q => f q y - f q x)
      (fun α => R α y - R α x) l _ ((hLe l y).sub (hLe l x))
    intro α q hqα hαl
    exact ⟨hRl α q hqα x y hxy, hRleft α l hαl x y hxy⟩
  have hright (l x : ℝ) :
      Tendsto (fun α => R α x) (𝓝[>] l) (𝓝 (R l x)) := by
    rcases le_total 0 x with hx | hx
    · simpa only [hRp, sub_zero] using hrightInc l 0 x hx
    · simpa only [hRp, zero_sub, neg_neg] using (hrightInc l x 0 hx).neg
  have hleft (l x : ℝ) :
      Tendsto (fun α => R α x) (𝓝[<] l) (𝓝 (L l x)) := by
    rcases le_total 0 x with hx | hx
    · simpa only [hRp, hLp, sub_zero] using hleftInc l 0 x hx
    · simpa only [hRp, hLp, zero_sub, neg_neg] using (hleftInc l x 0 hx).neg
  -- Upgrade the scalar limits by monotone compact convergence on both half-lines.
  have hc := isCadlag_of_pointwise_one_sided_limits_provider R L hRp hRm hright hleft
  refine ⟨⟨R, hc.1⟩, ⟨hR, hRp, hRm, ?_, ?_⟩, ?_⟩
  · intro l a b hal hlb
    exact ⟨hRl l a hal, hRh l b hlb⟩
  · intro l
    exact ⟨L l, hLp l, hL l, hc.2 l, hRL l,
      fun q hq => ⟨hLhi l q hq.ge, hRlo l q hq.le⟩⟩
  · intro G hG
    apply Subtype.ext
    funext l
    obtain ⟨u, hu⟩ := rationalAbove_sequence l
    have := hu.neBot
    exact tendsto_nhds_unique (hG.1 l) (hR l)



/-- The unique measurable extension map on the pinned increment-ordered subtype,
as defined by H `eqn:KPZHdef` (KH-E22). -/
theorem existsUnique_measurable_cadlag_extension_provider :
    ∃! ext : MonotoneRationalProfiles → CadlagPath C(ℝ, ℝ),
      Measurable ext ∧ ∀ f : MonotoneRationalProfiles, ∀ l : ℝ,
        Tendsto f.1 (rationalAbove l) (𝓝 ((ext f).1 l)) := by
  classical
  -- Choose only from the existence and uniqueness theorem just proved.
  choose ext hext using fun f : MonotoneRationalProfiles =>
    (existsUnique_cadlag_extension_provider f.1 f.2.1 f.2.2).exists
  have hm : Measurable ext := by
    apply (measurable_iff_eval_provider ext).mpr
    intro l
    obtain ⟨u, hu⟩ := rationalAbove_sequence l
    -- A fixed rational approximating sequence makes every extension coordinate measurable.
    apply measurable_of_tendsto_metrizable
      (f := fun n (f : MonotoneRationalProfiles) => f.1 (u n))
    · intro n
      exact (measurable_pi_apply (u n)).comp measurable_subtype_coe
    · apply tendsto_pi_nhds.mpr
      intro f
      exact ((hext f).1 l).comp hu
  refine ⟨ext, ⟨hm, fun f l => (hext f).1 l⟩, ?_⟩
  -- Uniqueness holds coordinatewise, independently of the measurability premise.
  intro other hother
  funext f
  apply Subtype.ext
  funext l
  obtain ⟨u, hu⟩ := rationalAbove_sequence l
  have := hu.neBot
  exact tendsto_nhds_unique (hother.2 f l) ((hext f).1 l)

end PathLaws.Cadlag
