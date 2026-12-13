module

public import KPZErgodicity.Main.Green.StationaryRationalExit
public import KPZErgodicity.Main.Busemann.BrownianRatioBracket
public import KPZErgodicity.Main.Busemann.GreenRealRatioLimit
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Main.GreenReconstruction.SignedSideLimit

@[expose] public section

open Filter
open scoped Topology

namespace KPZErgodicity

/-- The physical cuts at width `η` enclose the duration-based cuts at width
`η / 2` from `exists_stationary_rational_exit_subsequence`, eventually along
any strictly increasing natural subsequence. -/
theorem stationary_rational_ratio_inner_cuts (u : ℕ → ℕ) (hu : StrictMono u)
    (lam η t : ℝ) (hη : 0 < η) :
    ∀ᶠ k in atTop,
      (lam - η) * (u k : ℝ) ≤ (lam - η / 2) * ((u k : ℝ) + t) ∧
      (lam + η / 2) * ((u k : ℝ) + t) ≤ (lam + η) * (u k : ℝ) := by
  -- The growing half-width eventually dominates both fixed time corrections.
  have hdiv : Tendsto (fun k : ℕ => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hhalf : 0 < η / 2 := by positivity
  have hlarge : ∀ᶠ k in atTop,
      max |(lam - η / 2) * t| |(lam + η / 2) * t| / (η / 2) ≤ (u k : ℝ) :=
    hdiv.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with k hk
  have hm := le_max_left |(lam - η / 2) * t| |(lam + η / 2) * t|
  have hp := le_max_right |(lam - η / 2) * t| |(lam + η / 2) * t|
  have hbound : max |(lam - η / 2) * t| |(lam + η / 2) * t| ≤
      (u k : ℝ) * (η / 2) := (div_le_iff₀ hhalf).1 hk
  have hm' := neg_abs_le ((lam - η / 2) * t)
  have hp' := le_abs_self ((lam + η / 2) * t)
  constructor <;> nlinarith only [hm, hp, hbound, hm', hp']

 /-- The physical band exterior lies in the two duration-based closed tails
from `exists_stationary_rational_exit_subsequence`, eventually. -/
theorem stationary_rational_ratio_exterior_subset (u : ℕ → ℕ) (hu : StrictMono u)
    (lam η t : ℝ) (hη : 0 < η) :
    ∀ᶠ k in atTop,
      (Set.Ioo ((lam - η) * (u k : ℝ)) ((lam + η) * (u k : ℝ)))ᶜ ⊆
        Set.Iic ((lam - η / 2) * ((u k : ℝ) + t)) ∪
        Set.Ici ((lam + η / 2) * ((u k : ℝ) + t)) := by
  -- Inclusion follows from the two cut comparisons, including their boundaries.
  filter_upwards [stationary_rational_ratio_inner_cuts u hu lam η t hη] with k hk
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union,
    Set.mem_Iic, Set.mem_Ici] at hz ⊢
  exact hz.elim (fun h => Or.inl (h.trans hk.1)) (fun h => Or.inr (hk.2.trans h))

 /-- For the cuts used in `brownian_start_ratio_exit_bracket`, the exterior
integral is bounded by the two closed-tail integrals. -/
theorem stationary_rational_ratio_exterior_integral_le
    (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) (hnonneg : ∀ z, 0 ≤ f z)
    (lo hi left right : ℝ) (hband : lo < hi) (hleft : lo ≤ left)
    (hright : right ≤ hi) :
    (∫ z in (Set.Ioo lo hi)ᶜ, f z) ≤
      (∫ z in Set.Iic left, f z) + ∫ z in Set.Ici right, f z := by
  -- Split the exterior into disjoint closed half-lines.
  have hsplit : (Set.Ioo lo hi)ᶜ = Set.Iic lo ∪ Set.Ici hi := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union,
      Set.mem_Iic, Set.mem_Ici]
  have hdis : Disjoint (Set.Iic lo) (Set.Ici hi) := by
    rw [Set.disjoint_left]
    intro z hzlo hzhi
    exact (not_le_of_gt hband) (hzhi.trans hzlo)
  rw [hsplit, MeasureTheory.setIntegral_union hdis measurableSet_Ici
    hf.integrableOn hf.integrableOn]
  -- Monotonicity of integrals transfers each outer tail to its inner cut.
  have hl : (∫ z in Set.Iic lo, f z) ≤ ∫ z in Set.Iic left, f z := by
    apply MeasureTheory.setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall hnonneg)
    exact Filter.Eventually.of_forall (fun z hz => hz.trans hleft)
  have hr : (∫ z in Set.Ici hi, f z) ≤ ∫ z in Set.Ici right, f z := by
    apply MeasureTheory.setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall hnonneg)
    exact Filter.Eventually.of_forall (fun z hz => hright.trans hz)
  exact add_le_add hl hr

 /-- The closed-tail limits of `exists_stationary_rational_exit_subsequence`
control the physical-band exterior fraction used by
`brownian_start_ratio_exit_bracket`. -/
theorem stationary_rational_ratio_exterior_fraction_tendsto
    (u : ℕ → ℕ) (hu : StrictMono u) (lam η t : ℝ) (hη : 0 < η)
    (f : ℕ → ℝ → ℝ) (H : ℕ → ℝ)
    (hf : ∀ k, MeasureTheory.Integrable (f k))
    (hnonneg : ∀ k z, 0 ≤ f k z) (hH : ∀ k, 0 < H k)
    (hleft : Tendsto (fun k => (∫ z in Set.Iic
      ((lam - η / 2) * ((u k : ℝ) + t)), f k z) / H k) atTop (nhds 0))
    (hright : Tendsto (fun k => (∫ z in Set.Ici
      ((lam + η / 2) * ((u k : ℝ) + t)), f k z) / H k) atTop (nhds 0)) :
    Tendsto (fun k => (∫ z in (Set.Ioo ((lam - η) * (u k : ℝ))
      ((lam + η) * (u k : ℝ)))ᶜ, f k z) / H k) atTop (nhds 0) := by
  -- Both duration-based fractions vanish, so their sum vanishes.
  have hsum : Tendsto (fun k => (∫ z in Set.Iic
      ((lam - η / 2) * ((u k : ℝ) + t)), f k z) / H k +
      (∫ z in Set.Ici ((lam + η / 2) * ((u k : ℝ) + t)), f k z) / H k)
      atTop (nhds 0) := by
    simpa only [add_zero] using hleft.add hright
  have huone : ∀ᶠ k in atTop, 1 ≤ u k :=
    hu.tendsto_atTop.eventually (eventually_ge_atTop 1)
  -- Compare the exterior with the two tails, then squeeze above zero.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · filter_upwards [] with k
    exact div_nonneg (MeasureTheory.integral_nonneg (hnonneg k)) (hH k).le
  · filter_upwards [stationary_rational_ratio_inner_cuts u hu lam η t hη, huone] with k hc hk
    have huk : (0 : ℝ) < u k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
    have hband : (lam - η) * (u k : ℝ) < (lam + η) * (u k : ℝ) := by
      nlinarith only [mul_pos hη huk]
    have hb := stationary_rational_ratio_exterior_integral_le (f k) (hf k)
      (hnonneg k) _ _ _ _ hband hc.1 hc.2
    rw [← add_div]
    exact div_le_div_of_nonneg_right hb (hH k).le

 /-- The two-stage squeeze needed after `brownian_start_ratio_exit_bracket`:
first choose a comparison index, then let the physical index tend to infinity. -/
theorem stationary_rational_ratio_two_stage_squeeze
    (q : ℕ → ℝ) (lower upper : ℕ → ℕ → ℝ) (l r : ℕ → ℝ) (a : ℝ)
    (hl : ∀ j, Tendsto (lower j) atTop (nhds (l j)))
    (hr : ∀ j, Tendsto (upper j) atTop (nhds (r j)))
    (hbound : ∀ j, ∀ᶠ k in atTop, lower j k ≤ q k ∧ q k ≤ upper j k)
    (hll : Tendsto l atTop (nhds a)) (hrr : Tendsto r atTop (nhds a)) :
    Tendsto q atTop (nhds a) := by
  rw [Metric.tendsto_atTop] at hll hrr ⊢
  intro ε hε
  -- Choose one fixed comparison index whose two limits are near the target.
  obtain ⟨N, hN⟩ := hll (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := hrr (ε / 2) (by positivity)
  let j := max N M
  have hjl := hN j (le_max_left _ _)
  have hjr := hM j (le_max_right _ _)
  -- At this fixed index the bracket terms approach their comparison limits.
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hl j)) (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp (hr j)) (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hbound j)
  refine ⟨max (max K L) T, ?_⟩
  intro k hk
  have hkl := hK k ((le_max_left K L).trans ((le_max_left _ _).trans hk))
  have hkr := hL k ((le_max_right K L).trans ((le_max_left _ _).trans hk))
  have hkb := hT k ((le_max_right _ _).trans hk)
  rw [Real.dist_eq, abs_lt] at hjl hjr hkl hkr ⊢
  constructor <;> linarith [hjl.1, hjl.2, hjr.1, hjr.2, hkl.1, hkl.2, hkr.1, hkr.2, hkb.1, hkb.2]

 /-- The field event combines the real-time ratio limits, signed side limits,
and fixed-rational sign equality from `green_ratio_limit_real_time_ae`,
`original_noise_busemann_signed_side_limit`, and
`original_noise_busemann_fixed_slope_sign_eq`. -/
theorem stationary_rational_ratio_field_event
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM] :
    ∀ᵐ p ∂P.1.prod BM,
      (∀ lam : ℚ, B p.1 (lam : ℝ) .minus = B p.1 (lam : ℝ) .plus) ∧
      (∀ (s x t y lam : ℝ) (sig : BusemannSign),
        Tendsto (fun mu : ℝ => B p.1 mu sig ((s,x),(t,y))) (𝓝[<] lam)
          (𝓝 (B p.1 lam .minus ((s,x),(t,y)))) ∧
        Tendsto (fun mu : ℝ => B p.1 mu sig ((s,x),(t,y))) (𝓝[>] lam)
          (𝓝 (B p.1 lam .plus ((s,x),(t,y))))) ∧
      (∀ (lam : ℚ) (s t x y : ℝ), ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z p.1) (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (nhds (Real.exp (B p.1 (lam : ℝ) .minus ((s,x),(t,y)))))) := by
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  -- Convert completed-measure facts before intersecting the countable slopes.
  have hsign (lam : ℚ) : ∀ᵐ ω ∂P.1,
      B ω (lam : ℝ) .minus = B ω (lam : ℝ) .plus := by
    have h := original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB lam
    change ∀ᵐ ω ∂P.1.completion, _ at h
    rw [MeasureTheory.Measure.ae_completion] at h
    exact h
  have hside := original_noise_busemann_signed_side_limit P.1 W Z B hB
  change ∀ᵐ ω ∂P.1.completion, _ at hside
  rw [MeasureTheory.Measure.ae_completion] at hside
  have hdense := hB.2.2.2
  change ∀ᵐ ω ∂P.1.completion, _ at hdense
  rw [MeasureTheory.Measure.ae_completion] at hdense
  have hfield : ∀ᵐ ω ∂P.1,
      (∀ lam : ℚ, B ω (lam : ℝ) .minus = B ω (lam : ℝ) .plus) ∧
      (∀ (s x t y lam : ℝ) (sig : BusemannSign),
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[<] lam)
          (𝓝 (B ω lam .minus ((s,x),(t,y)))) ∧
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[>] lam)
          (𝓝 (B ω lam .plus ((s,x),(t,y))))) ∧
      (∀ (lam : ℚ) (s t x y : ℝ), ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z ω) (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (nhds (Real.exp (B ω (lam : ℝ) .minus ((s,x),(t,y)))))) := by
    filter_upwards [MeasureTheory.ae_all_iff.mpr hsign, hside, hdense,
      green_ratio_limit_real_time_ae P.1 W hW Z hZ] with ω hs ht hd hg
    exact ⟨hs, ht, fun lam s t x y => hg lam _ (hd.1 lam) s t x y⟩
  -- Pull the single noise event back to the Brownian product.
  exact (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae hfield

 /-- Reindex the literal rays in `green_ratio_limit_real_time_ae` along the
original strictly increasing subsequence, without choosing a new subsequence. -/
theorem stationary_rational_ratio_reindex
    (z : GreensCDRP.NormalizedGreenFunction) (u : ℕ → ℕ) (hu : StrictMono u)
    (lam : ℚ) (s t x y a : ℝ) (v : ℕ → ℝ)
    (hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) s x t y (v n))
    (hlim : Tendsto v atTop (nhds a)) :
    (∀ᶠ k : ℕ in atTop, is_point_source_ratio z (-(u k : ℝ))
      ((lam : ℝ) * (u k : ℝ)) s x t y (v (u k - 1))) ∧
    Tendsto (fun k => v (u k - 1)) atTop (nhds a) := by
  -- Subtracting one from a diverging natural index still diverges.
  have hindex : Tendsto (fun k => u k - 1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hu.tendsto_atTop
  refine ⟨?_, hlim.comp hindex⟩
  -- On the cofinal suffix, the literal ray has length exactly `u k`.
  filter_upwards [hindex.eventually hv,
    hu.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk hkone
  have heq : ((u k - 1 : ℕ) : ℝ) + 1 = (u k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hkone
  simpa only [heq] using hk

 /-- The signed side limits from `original_noise_busemann_signed_side_limit`
along the positive widths `1 / (j + 1)` give the comparison exponentials. -/
theorem stationary_rational_ratio_comparison_limits
    (f : ℝ → ℝ) (lam c : ℝ)
    (hl : Tendsto f (𝓝[<] lam) (𝓝 c)) (hr : Tendsto f (𝓝[>] lam) (𝓝 c)) :
    Tendsto (fun j : ℕ => Real.exp (f (lam - 1 / ((j : ℝ) + 1))))
        atTop (𝓝 (Real.exp c)) ∧
      Tendsto (fun j : ℕ => Real.exp (f (lam + 1 / ((j : ℝ) + 1))))
        atTop (𝓝 (Real.exp c)) := by
  -- The rational comparison widths are positive and tend to zero.
  have hη : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hminus : Tendsto (fun j : ℕ => lam - 1 / ((j : ℝ) + 1)) atTop (𝓝[<] lam) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall ?_⟩
    · simpa only [sub_zero] using tendsto_const_nhds.sub hη
    · intro j
      change lam - 1 / ((j : ℝ) + 1) < lam
      have : 0 < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
      linarith
  have hplus : Tendsto (fun j : ℕ => lam + 1 / ((j : ℝ) + 1)) atTop (𝓝[>] lam) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall ?_⟩
    · simpa only [add_zero] using tendsto_const_nhds.add hη
    · intro j
      change lam < lam + 1 / ((j : ℝ) + 1)
      have : 0 < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
      linarith
  -- Continuity of exp transfers each one-sided cocycle limit.
  exact ⟨Real.continuous_exp.continuousAt.tendsto.comp (hl.comp hminus),
    Real.continuous_exp.continuousAt.tendsto.comp (hr.comp hplus)⟩

 /-- The physical exterior fraction vanishes by the width `η / 2` closed
tails of `exists_stationary_rational_exit_subsequence`. -/
theorem stationary_rational_ratio_physical_exterior
    {Ω : Type*} (z : GreensCDRP.NormalizedGreenFunction) (b : C(ℝ, ℝ))
    (V : BrownianStartFamily Ω) (p : BrownianStartSample Ω)
    (u : ℕ → ℕ) (hu : StrictMono u) (lam t x η : ℚ) (hη : 0 < η)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (hsol : ∀ n : ℕ, is_brownian_start_solution z b (lam : ℝ) (-(n : ℝ))
      (V (-(n : ℝ), (lam : ℝ)) p))
    (htails : let S : ℕ → ℝ := fun k => -(u k : ℝ)
      let d : ℕ → ℝ := fun k => (t : ℝ) - S k
      Tendsto (fun k => if h : S k < (t : ℝ) then
        (∫ w in Set.Iic (((lam : ℝ) - ((η / 2 : ℚ) : ℝ)) * d k),
          AppendixC.green z (S k) w (t : ℝ) (x : ℝ) h *
            Real.exp (b w + (lam : ℝ) * w)) /
          brownianStartValue (S k) (V (S k, (lam : ℝ)) p) (t : ℝ) h.le (x : ℝ)
        else 0) atTop (nhds 0) ∧
      Tendsto (fun k => if h : S k < (t : ℝ) then
        (∫ w in Set.Ici (((lam : ℝ) + ((η / 2 : ℚ) : ℝ)) * d k),
          AppendixC.green z (S k) w (t : ℝ) (x : ℝ) h *
            Real.exp (b w + (lam : ℝ) * w)) /
          brownianStartValue (S k) (V (S k, (lam : ℝ)) p) (t : ℝ) h.le (x : ℝ)
        else 0) atTop (nhds 0)) :
    let S : ℕ → ℝ := fun k => -(u k : ℝ)
    Tendsto (fun k => if h : S k < (t : ℝ) then
      (∫ w in (Set.Ioo (((lam : ℝ) - (η : ℝ)) * (u k : ℝ))
        (((lam : ℝ) + (η : ℝ)) * (u k : ℝ)))ᶜ,
        AppendixC.green z (S k) w (t : ℝ) (x : ℝ) h *
          Real.exp (b w + (lam : ℝ) * w)) /
        brownianStartValue (S k) (V (S k, (lam : ℝ)) p) (t : ℝ) h.le (x : ℝ)
      else 0) atTop (nhds 0) := by
  classical
  -- A deterministic suffix makes every source earlier than the fixed terminal time.
  have hdiv : Tendsto (fun k : ℕ => (u k : ℝ) + (t : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (t : ℝ) tendsto_natCast_atTop_atTop).comp
      hu.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually (eventually_gt_atTop 0))
  let u' : ℕ → ℕ := fun k => u (k + N)
  have hu' : StrictMono u' := fun _ _ h => hu (Nat.add_lt_add_right h N)
  have hst (k : ℕ) : -(u' k : ℝ) < (t : ℝ) := by
    have h := hN (k + N) (Nat.le_add_left N k)
    dsimp [u'] at *
    linarith
  let f (k : ℕ) (w : ℝ) := AppendixC.green z (-(u' k : ℝ)) w (t : ℝ) (x : ℝ)
    (hst k) * Real.exp (b w + (lam : ℝ) * w)
  let H (k : ℕ) := brownianStartValue (-(u' k : ℝ))
    (V (-(u' k : ℝ), (lam : ℝ)) p) (t : ℝ) (hst k).le (x : ℝ)
  -- The physical solution gives integrability and a strictly positive value.
  have hc (k : ℕ) := brownian_exit_partition_certificates z b (lam : ℝ)
    (-(u' k : ℝ)) (t : ℝ) (x : ℝ) (hst k) _ (hsol (u' k))
  have hf (k : ℕ) : MeasureTheory.Integrable (f k) := (hc k).1
  have hH (k : ℕ) : 0 < H k := (hc k).2.1
  have hnonneg (k : ℕ) (w : ℝ) : 0 ≤ f k w :=
    (mul_pos (brownian_exit_green_pos z hz _ _ _ _ (hst k)) (Real.exp_pos _)).le
  -- Compose both accepted tails with the same finite shift.
  have hl : Tendsto (fun k => (∫ w in Set.Iic
      (((lam : ℝ) - (η : ℝ) / 2) * ((u' k : ℝ) + (t : ℝ))), f k w) / H k)
      atTop (nhds 0) := by
    have h := htails.1.comp (tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards [] with k
    dsimp only [Function.comp_apply]
    rw [dite_eq_left (show -(u (k + N) : ℝ) < (t : ℝ) from hst k)]
    simp only [Rat.cast_div, Rat.cast_ofNat, sub_neg_eq_add, add_comm, f, H, u']
  have hr : Tendsto (fun k => (∫ w in Set.Ici
      (((lam : ℝ) + (η : ℝ) / 2) * ((u' k : ℝ) + (t : ℝ))), f k w) / H k)
      atTop (nhds 0) := by
    have h := htails.2.comp (tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards [] with k
    dsimp only [Function.comp_apply]
    rw [dite_eq_left (show -(u (k + N) : ℝ) < (t : ℝ) from hst k)]
    simp only [Rat.cast_div, Rat.cast_ofNat, sub_neg_eq_add, add_comm, f, H, u']
  -- Squeeze the exterior fraction, then remove the fixed shift.
  have h := stationary_rational_ratio_exterior_fraction_tendsto u' hu' (lam : ℝ)
    (η : ℝ) (t : ℝ) (by exact_mod_cast hη) f H hf hnonneg hH hl hr
  apply (tendsto_add_atTop_iff_nat N).1
  apply h.congr'
  filter_upwards [] with k
  simp only [dite_eq_left (hst k), f, H, u']

 /-- The literal rays of `green_ratio_limit_real_time_ae` give the physical
point-source ratio on the same subsequence, with inadmissible terms totalized. -/
theorem stationary_rational_ratio_physical_point_limit
    (z : GreensCDRP.NormalizedGreenFunction) (u : ℕ → ℕ) (hu : StrictMono u)
    (lam : ℚ) (t x y a : ℝ) (v : ℕ → ℝ)
    (hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) t x t y (v n))
    (hlim : Tendsto v atTop (nhds a)) :
    Tendsto (fun k => if h : -(u k : ℝ) < t then
      AppendixC.green z (-(u k : ℝ)) ((lam : ℝ) * (u k : ℝ)) t y h /
        AppendixC.green z (-(u k : ℝ)) ((lam : ℝ) * (u k : ℝ)) t x h
      else 0) atTop (nhds a) := by
  -- Reindex the literal ray; its certificate supplies the physical guard.
  have h := stationary_rational_ratio_reindex z u hu lam t t x y a v hv hlim
  apply h.2.congr'
  filter_upwards [h.1] with k hk
  obtain ⟨hst, _, _, heq⟩ := hk
  rw [dite_eq_left hst]
  exact heq

 /-- Reversing a positive endpoint ratio in `brownian_start_ratio_exit_bracket`
inverts its positive exponential limit. -/
theorem stationary_rational_ratio_reverse
    (hx hy : ℕ → ℝ) (c : ℝ)
    (hlim : Tendsto (fun k => hx k / hy k) atTop (nhds (Real.exp c))) :
    Tendsto (fun k => hy k / hx k) atTop (nhds (Real.exp (-c))) := by
  -- The inverse of the exponential limit is nonzero.
  have h := hlim.inv₀ (Real.exp_ne_zero c)
  simpa only [inv_div, Real.exp_neg] using h

 /-- Reversal of the signed cocycle holds on a common product event, by
`original_noise_busemann_additivity`. -/
theorem stationary_rational_ratio_reversal_event
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM] :
    ∀ᵐ p ∂P.1.prod BM, ∀ (lam : ℝ) (sig : BusemannSign) (t x y : ℝ),
      B p.1 lam sig ((t,y),(t,x)) = - B p.1 lam sig ((t,x),(t,y)) := by
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  have ha := original_noise_busemann_additivity P.1 W Z B hB
  change ∀ᵐ ω ∂P.1.completion, _ at ha
  rw [MeasureTheory.Measure.ae_completion] at ha
  -- Additivity gives zero on the diagonal and then endpoint reversal.
  have hr : ∀ᵐ ω ∂P.1, ∀ (lam : ℝ) (sig : BusemannSign) (t x y : ℝ),
      B ω lam sig ((t,y),(t,x)) = - B ω lam sig ((t,x),(t,y)) := by
    filter_upwards [ha] with ω hω
    intro lam sig t x y
    have hz := hω lam sig t x t x t x
    have h := hω lam sig t x t y t x
    linarith only [hz, h]
  -- Preserve this noise event under the product projection.
  exact (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae hr

/-- `exists_stationary_rational_exit_subsequence` and
`green_ratio_limit_real_time_ae` give the actual Brownian-start spatial ratios
on the original common subsequence, by `brownian_start_ratio_exit_bracket`. -/
theorem exists_stationary_rational_ratio_subsequence
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ)
      (E : Set (BrownianStartSample HermiteSobolev.HDual)),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      StrictMono u ∧ MeasurableSet E ∧ P.1.prod BM E = 1 ∧
      (∀ p ∈ E, ∀ (n : ℕ) (lam : ℚ),
        is_brownian_start_solution (Z p.1) p.2 (lam : ℝ) (-(n : ℝ))
          (V (-(n : ℝ), (lam : ℝ)) p)) ∧
      ∀ p ∈ E, ∀ (lam t x y : ℚ),
        Tendsto (fun k => if h : -(u k : ℝ) < (t : ℝ) then
          brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
              (t : ℝ) h.le (y : ℝ) /
            brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
              (t : ℝ) h.le (x : ℝ)
          else 0) atTop (nhds (Real.exp (B p.1 (lam : ℝ) .minus
            (((t : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ)))))) := by
  classical
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  -- Retain the accepted physical family and deterministic subsequence unchanged.
  obtain ⟨V, u, F, hVm, hV, _, hu, hFm, hF, hsol, hTP, _, htail⟩ :=
    exists_stationary_rational_exit_subsequence ι U R P W hW hrecall Z hZ BM hBM
  -- Remove a measurable null hull before choosing any rational parameters.
  have he := (stationary_rational_ratio_field_event ι P W hW hrecall Z hZ B hB BM).and
    (stationary_rational_ratio_reversal_event ι P W Z B hB BM)
  obtain ⟨N, hNsub, hNm, hNzero⟩ := MeasureTheory.exists_measurable_superset_of_null
    (MeasureTheory.ae_iff.1 he)
  have hE : P.1.prod BM (F ∩ Nᶜ) = 1 := by
    have hf : P.1.prod BM Fᶜ = 0 := by
      rw [MeasureTheory.measure_compl hFm (MeasureTheory.measure_ne_top _ F), hF,
        MeasureTheory.measure_univ]; simp
    have hc : P.1.prod BM (F ∩ Nᶜ)ᶜ = 0 := by
      rw [Set.compl_inter, compl_compl]
      exact MeasureTheory.measure_union_null hf hNzero
    simpa using MeasureTheory.measure_of_measure_compl_eq_zero hc
  refine ⟨V, u, F ∩ Nᶜ, hVm, hV, hu, hFm.inter hNm.compl, hE,
    fun p hp => hsol p hp.1, ?_⟩
  intro p hp lam t x y
  have hg := Classical.byContradiction (fun h => hp.2 (hNsub h))
  obtain ⟨⟨hsign, hside, hpoint⟩, hrev⟩ := hg
  have hst : ∀ᶠ k in atTop, -(u k : ℝ) < (t : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).eventually
      (eventually_gt_atTop (-(t : ℝ)))
    filter_upwards [h] with k hk
    change -(t : ℝ) < (u k : ℝ) at hk
    linarith only [hk]
  let H (v : ℚ) (k : ℕ) := if h : -(u k : ℝ) < (t : ℝ) then
    brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
      (t : ℝ) h.le (v : ℝ) else 0
  have ordered (x y : ℚ) (hxy : x ≤ y) :
      Tendsto (fun k => H y k / H x k) atTop
        (nhds (Real.exp (B p.1 (lam : ℝ) .minus ((t,x),(t,y))))) := by
    let Q (l : ℚ) (k : ℕ) := if h : -(u k : ℝ) < (t : ℝ) then
      AppendixC.green (Z p.1) (-(u k : ℝ)) ((l : ℝ) * (u k : ℝ)) t y h /
        AppendixC.green (Z p.1) (-(u k : ℝ)) ((l : ℝ) * (u k : ℝ)) t x h else 0
    let J (η v : ℚ) (k : ℕ) := if h : -(u k : ℝ) < (t : ℝ) then
      (∫ w in (Set.Ioo (((lam : ℝ) - (η : ℝ)) * (u k : ℝ))
        (((lam : ℝ) + (η : ℝ)) * (u k : ℝ)))ᶜ,
        AppendixC.green (Z p.1) (-(u k : ℝ)) w t v h *
          Real.exp (p.2 w + (lam : ℝ) * w)) / H v k else 0
    have hQ (l : ℚ) : Tendsto (Q l) atTop
        (nhds (Real.exp (B p.1 (l : ℝ) .minus ((t,x),(t,y))))) := by
      -- Reindex the literal rays by u k - 1, whose lengths eventually equal u k.
      obtain ⟨v, hv, hvlim⟩ := hpoint l t t x y
      exact stationary_rational_ratio_physical_point_limit _ u hu l t x y _ v hv hvlim
    have hJ (η v : ℚ) (hη : 0 < η) : Tendsto (J η v) atTop (nhds 0) := by
      -- The width η/2 duration band lies inside the physical width η band.
      have ht := htail p hp.1 lam t v (η / 2) (by positivity)
      have h := stationary_rational_ratio_physical_exterior (Z p.1) p.2 V p u hu
        lam t v η hη (hTP p hp.1) (fun n => hsol p hp.1 n lam) ⟨ht.2.2, ht.2.1⟩
      apply h.congr'
      filter_upwards [hst] with k hk
      simp only [J, H, dite_eq_left hk]
    let η (j : ℕ) : ℚ := 1 / ((j : ℚ) + 1)
    have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
    let l (j : ℕ) := Real.exp (B p.1 ((lam - η j : ℚ) : ℝ) .minus ((t,x),(t,y)))
    let r (j : ℕ) := Real.exp (B p.1 ((lam + η j : ℚ) : ℝ) .minus ((t,x),(t,y)))
    -- For each fixed width, take k to infinity while retaining the exterior corrections.
    have hl (j : ℕ) : Tendsto (fun k => Q (lam - η j) k * (1 - J (η j) x k))
        atTop (nhds (l j)) := by
      simpa only [mul_one, sub_zero] using
        (hQ (lam - η j)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hJ _ x (hη j)))
    have hr (j : ℕ) : Tendsto (fun k => Q (lam + η j) k / (1 - J (η j) y k))
        atTop (nhds (r j)) := by
      have hh := (hQ (lam + η j)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hJ _ y (hη j))) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      change Tendsto (fun k => Q (lam + η j) k / (1 - J (η j) y k))
        atTop (nhds (r j / (1 - 0))) at hh
      simpa only [sub_zero, div_one] using hh
    have hb (j : ℕ) : ∀ᶠ k in atTop,
        Q (lam - η j) k * (1 - J (η j) x k) ≤ H y k / H x k ∧
        H y k / H x k ≤ Q (lam + η j) k / (1 - J (η j) y k) := by
      have hret : Tendsto (fun k => 1 - J (η j) y k) atTop (nhds 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hJ _ y (hη j))
      filter_upwards [hst, hu.tendsto_atTop.eventually (eventually_gt_atTop 0),
        hret.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with k hk hku hpos
      have hband : ((lam : ℝ) - (η j : ℝ)) * (u k : ℝ) <
          ((lam : ℝ) + (η j : ℝ)) * (u k : ℝ) := by
        have he : (0 : ℝ) < (η j : ℝ) := by exact_mod_cast hη j
        have hu0 : (0 : ℝ) < (u k : ℝ) := by exact_mod_cast hku
        nlinarith only [mul_pos he hu0]
      have h := brownian_start_ratio_exit_bracket (Z p.1) (hTP p hp.1) p.2
        (-(u k : ℝ)) t x y lam _ _ hk (by exact_mod_cast hxy) hband _ (hsol p hp.1 (u k) lam)
      dsimp only [Q, J, H] at hpos ⊢
      simp only [dite_eq_left hk, Rat.cast_sub, Rat.cast_add] at hpos ⊢
      exact ⟨h.2.2.1, (le_div_iff₀ hpos).2 h.2.2.2⟩
    -- Only after the fixed-width limits do we send the comparison width to zero.
    have hs := hside t x t y lam .minus
    rw [← hsign lam] at hs
    have hc := stationary_rational_ratio_comparison_limits
      (fun a => B p.1 a .minus ((t,x),(t,y))) lam _ hs.1 hs.2
    have hll : Tendsto l atTop (nhds (Real.exp (B p.1 (lam : ℝ) .minus ((t,x),(t,y))))) := by
      simpa only [l, η, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one] using hc.1
    have hrr : Tendsto r atTop (nhds (Real.exp (B p.1 (lam : ℝ) .minus ((t,x),(t,y))))) := by
      simpa only [r, η, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hc.2
    exact stationary_rational_ratio_two_stage_squeeze _ _ _ _ _ _ hl hr hb hll hrr
  -- Reversed endpoints use inversion and cocycle reversal on the very same event.
  have hlim : Tendsto (fun k => H y k / H x k) atTop
      (nhds (Real.exp (B p.1 (lam : ℝ) .minus ((t,x),(t,y))))) := by
    rcases le_total x y with hxy | hyx
    · exact ordered x y hxy
    · have h := stationary_rational_ratio_reverse (H x) (H y) _ (ordered y x hyx)
      rw [hrev lam .minus t x y, neg_neg] at h
      exact h
  apply hlim.congr'
  filter_upwards [hst] with k hk
  simp only [H, dite_eq_left hk]

end KPZErgodicity
