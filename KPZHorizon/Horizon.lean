module

public import KPZHorizon.HorizonAux

@[expose] public section

/-!
# KPZ horizon providers

Source: H, Proposition 2.10 `prop:KPZH_cons`, `eqn:KPZHdef`,
`eqn:KHbig_mont`, and Theorem 2.11(i–iii).
Finite laws determine the coordinate law and its invariances. The same
transformed families also define càdlàg paths. No horizon law is selected here.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `FY500` on rational drifts: unbundle the approved vector-valued
marginal to a tuple of continuous profiles. -/
theorem rational_horizon_tuple_law (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    {n : ℕ} (a : Fin n → ℚ) (ha : StrictMono a) :
    ∃ μ : Measure (Fin n → PinnedPath), is_mu β (rationalDrifts a ha) μ ∧
      (Q : Measure (ℚ → C(ℝ, ℝ))).map (fun f i => f (a i)) =
        μ.map (fun Y i => (Y i).1) := by
  obtain ⟨μ, hμ, he⟩ := hQ n a ha
  refine ⟨μ, hμ, ?_⟩
  have h := congrArg (fun M => M.map PathLaws.WholeLine.unbundleProfiles) he
  have ma : Measurable (fun f : ℚ → C(ℝ, ℝ) => fun i => f (a i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (a i)
  rw [Measure.map_map PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
    (show Measurable (fun f : ℚ → C(ℝ, ℝ) =>
      PathLaws.WholeLine.bundleProfiles (fun i => f (a i))) from
      PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp ma),
    Measure.map_map PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
      (show Measurable (fun Y : Fin n → PinnedPath =>
        PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) from
        PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
          measurable_forget_pinning)] at h
  exact h

/-- H `mubetamont`: the rational law has a measurable full-measure
pinning/order domain and simultaneous strict order of rational profiles. -/
-- ERRATUM KH-E22: retain a measurable full-measure domain for the extension.
theorem rational_horizon_full_domain_provider (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q) :
    MeasurableSet rational_horizon_domain ∧
      (Q : Measure (ℚ → C(ℝ, ℝ))) rational_horizon_domain = 1 ∧
      ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))),
        f ∈ rational_horizon_order_event := by
  have hp (q : ℚ) : ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))), f q 0 = 0 := by
    have ha : StrictMono (fun _ : Fin 1 => q) := by
      intro i j hij
      exact False.elim ((ne_of_lt hij) (Subsingleton.elim i j))
    obtain ⟨μ, hμ, he⟩ := rational_horizon_tuple_law β Q hQ (fun _ : Fin 1 => q) ha
    have hx := ae_tuple_pinned β (rationalDrifts (fun _ : Fin 1 => q) ha)
      (Q : Measure (ℚ → C(ℝ, ℝ))) (fun f (_ : Fin 1) => f q)
      (Measurable.of_eval fun _ => measurable_pi_apply q) μ hμ he
    exact hx.mono fun f hf => hf 0
  have ho (p q : ℚ) (hpq : p < q) :
      ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))), increment_lt (f p) (f q) := by
    let a : Fin 2 → ℚ := ![p, q]
    have ha : StrictMono a := Fin.strictMono_iff_lt_succ.mpr (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hpq)
    obtain ⟨μ, hμ, he⟩ := rational_horizon_tuple_law β Q hQ a ha
    exact ae_tuple_increment_lt β (rationalDrifts a ha)
      (Q : Measure (ℚ → C(ℝ, ℝ))) (fun f i => f (a i))
      (Measurable.of_eval fun i => measurable_pi_apply (a i)) μ hμ he 0 1 rfl
  -- Countability makes all rational pinning and order assertions simultaneous.
  have hpall := ae_all_iff.mpr hp
  have hoall : ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))),
      f ∈ rational_horizon_order_event :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr (ho p q)
  have hd : ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))), f ∈ rational_horizon_domain := by
    filter_upwards [hpall, hoall] with f hfp hfo
    refine ⟨hfp, ?_⟩
    intro p q hpq x y hxy
    rcases hpq.eq_or_lt with heq | hlt
    · subst q
      exact le_rfl
    · rcases hxy.eq_or_lt with heq | hlt'
      · simp only [heq, sub_self, le_refl]
      · exact (hfo p q hlt x y hlt').le
  have hm : MeasurableSet rational_horizon_domain :=
    PathLaws.Cadlag.measurableSet_pinned_monotone_profiles_provider
  exact ⟨hm, (mem_ae_iff_prob_eq_one hm).mp hd, hoall⟩

/-- H `mubetamont`: a rational horizon law is unique whenever it exists;
sorting includes the empty marginal. -/
theorem rational_horizon_law_unique (β : PositiveTemperature)
    (P Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ)))
    (hP : is_rational_horizon_law β P) (hQ : is_rational_horizon_law β Q) :
    (P : Measure (ℚ → C(ℝ, ℝ))) = Q := by
  classical
  let R (A : Finset ℚ) : Measure (A → C(ℝ, ℝ)) :=
    (P : Measure (ℚ → C(ℝ, ℝ))).map A.restrict
  have hp : IsProjectiveLimit (P : Measure (ℚ → C(ℝ, ℝ))) R := fun _ => rfl
  apply hp.unique
  intro A
  let e := A.orderIsoOfFin rfl
  let a : Fin A.card → ℚ := A.orderEmbOfFin rfl
  have ha : StrictMono a := (A.orderEmbOfFin rfl).strictMono
  obtain ⟨μ, hμ, he⟩ := rational_horizon_tuple_law β P hP a ha
  obtain ⟨ν, hν, hf⟩ := rational_horizon_tuple_law β Q hQ a ha
  have hμν := mu_unique β (rationalDrifts a ha) μ ν hμ hν
  have htuple : (P : Measure (ℚ → C(ℝ, ℝ))).map (fun f i => f (a i)) =
      (Q : Measure (ℚ → C(ℝ, ℝ))).map (fun f i => f (a i)) := by
    rw [he, hf, hμν]
  have me : Measurable (fun Z : Fin A.card → C(ℝ, ℝ) => fun t : A => Z (e.symm t)) :=
    Measurable.of_eval fun t => measurable_pi_apply (e.symm t)
  have heq := congrArg (fun M => M.map (fun Z : Fin A.card → C(ℝ, ℝ) =>
    fun t : A => Z (e.symm t))) htuple
  rw [Measure.map_map me (Measurable.of_eval fun i => measurable_pi_apply (a i)),
    Measure.map_map me (Measurable.of_eval fun i => measurable_pi_apply (a i))] at heq
  have hid : (fun f : ℚ → C(ℝ, ℝ) => fun t : A => f (a (e.symm t))) = A.restrict := by
    funext f t
    exact congrArg f (congrArg Subtype.val (e.apply_symm_apply t))
  change (P : Measure (ℚ → C(ℝ, ℝ))).map
    (fun f t => f (a (e.symm t))) =
      (Q : Measure (ℚ → C(ℝ, ℝ))).map (fun f t => f (a (e.symm t))) at heq
  rw [hid] at heq
  exact heq.symm

/-- H `eqn:KPZHdef`: the rational law restricts to the actual measurable
full-measure pinning/order subtype, without a map on invalid trajectories. -/
theorem rational_horizon_subtype_law (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q) :
    ∃ QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles,
      (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val = Q := by
  obtain ⟨hm, hd, _⟩ := rational_horizon_full_domain_provider β Q hQ
  obtain ⟨QS, hQS, he⟩ := supported_subtype_law (Q : Measure (ℚ → C(ℝ, ℝ)))
    rational_horizon_domain hm ((mem_ae_iff_prob_eq_one hm).mpr hd)
  exact ⟨⟨QS, hQS⟩, he⟩

/-- H `prop:KPZH_cons`, items `itm:KPZHBM`, `itm:KPZH_dist`,
`itm:KPZH_mont`: the full characterization of `ℙ_β`, including uniqueness
from finite marginals alone. Brownian laws are for each deterministic drift;
the single measurable probability-one event quantifies over all drifts. -/
-- ERRATUM KH-E22: preserve deterministic marginal laws and simultaneous path properties.
theorem kpz_horizon_law_characterization_provider (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    is_kpz_horizon_law β μ ∧
      (∀ l : ℝ, PathLaws.is_two_sided_brownian_with_drift
        (PathLaws.Cadlag.eval l) μ 1 l) ∧
      MeasurableSet horizon_full_event ∧
      μ horizon_full_event = 1 ∧
      ∀ P : ProbabilityMeasure HorizonPath,
        is_kpz_horizon_law β P ↔ (P : Measure HorizonPath) = μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let r : HorizonPath → ℚ → C(ℝ, ℝ) := fun F q => F.1 (q : ℝ)
  have mr : Measurable r := Measurable.of_eval fun q =>
    PathLaws.Cadlag.measurable_eval_provider (q : ℝ)
  let Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ)) := ⟨μ.map r, inferInstance⟩
  have hQ : is_rational_horizon_law β Q := by
    intro n a ha
    obtain ⟨P, hP, he⟩ := hμ.2 n (rationalDrifts a ha)
    refine ⟨P, hP, ?_⟩
    change (μ.map r).map (fun f => PathLaws.WholeLine.bundleProfiles
      (fun i => f (a i))) = _
    rw [Measure.map_map
      (show Measurable (fun f : ℚ → C(ℝ, ℝ) =>
        PathLaws.WholeLine.bundleProfiles (fun i => f (a i))) from
        PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
          (Measurable.of_eval fun i => measurable_pi_apply (a i))) mr]
    exact he
  -- Rational supported laws give a single event of pinning and strict order.
  obtain ⟨hm, hd, ho⟩ := rational_horizon_full_domain_provider β Q hQ
  have hdomain : ∀ᵐ f ∂(Q : Measure (ℚ → C(ℝ, ℝ))), f ∈ rational_horizon_domain :=
    (mem_ae_iff_prob_eq_one hm).mpr hd
  have hrfull : ∀ᵐ F ∂μ, F ∈ horizon_full_event := by
    have hpull := ae_of_ae_map mr.aemeasurable (hdomain.and ho)
    filter_upwards [hpull] with F hF
    exact horizon_full_event_of_rational F hF.1.1 hF.2
  -- Right continuity extends this event to all real drifts; finite laws give uniqueness.
  exact ⟨hμ, horizon_brownian β μ hμ, measurableSet_horizon_full_event,
    (mem_ae_iff_prob_eq_one measurableSet_horizon_full_event).mp hrfull,
    fun P => ⟨fun hP => horizon_law_unique β P μ hP hμ, fun he => he.symm ▸ hμ⟩⟩

/-- H `eqwtKHmont` and `eqn:KHbig_mont`: every extension brackets its
real profiles by rational outer profiles and has the stated real one-sided
locally uniform limits. All parameters occur simultaneously. -/
-- ERRATUM KH-E22: rational bracketing yields càdlàg limits in the profile topology.
theorem rational_horizon_bracketing_provider
    (f : PathLaws.Cadlag.MonotoneRationalProfiles) (F : HorizonPath)
    (hF : is_rational_horizon_extension f F) :
    (∀ (l : ℝ) (a b : ℚ), (a : ℝ) < l → l < (b : ℝ) →
      PathLaws.Cadlag.increment_le (f.1 a) (F.1 l) ∧
        PathLaws.Cadlag.increment_le (F.1 l) (f.1 b)) ∧
      ∀ l : ℝ,
        Tendsto F.1 (𝓝[>] l) (𝓝 (F.1 l)) ∧
        Tendsto F.1 (𝓝[<] l) (𝓝 (horizonLeftProfile F l)) := by
  obtain ⟨G, hG, _⟩ := PathLaws.Cadlag.existsUnique_cadlag_extension_provider
    f.1 f.2.1 f.2.2
  -- Rational right limits identify any extension with the constructed one.
  have he : F = G := by
    apply Subtype.ext
    funext l
    obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence l
    have := hu.neBot
    exact tendsto_nhds_unique (hF l).1 (hG.1 l)
  subst G
  -- The common spatial modulus gives bracketing; the carrier gives both real limits.
  exact ⟨hG.2.2.2.1, fun l => ⟨(F.2.isRightContinuous l).tendsto,
    F.2.tendsto_nhdsLT_leftLim l⟩⟩

/-- H `thm:dist_invar`, `itm:shinv`: reanchoring each spatial profile
preserves the càdlàg dependence on drift. -/
theorem isCadlag_horizonReanchorFamily (a : ℝ) (F : HorizonPath) :
    IsCadlag (horizonReanchorFamily a F) :=
  F.2.continuous_comp (PathLaws.continuous_reanchorPath_provider a)

private theorem continuous_tTransform (γ : PositiveTemperature) (α : ℝ) :
    Continuous (tTransform γ α) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ, ℝ) × ℝ =>
    γ.1⁻¹ * p.1 (γ.1 ^ 2 * p.2) + α * p.2)
  exact (continuous_const.mul (continuous_eval.comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
      (continuous_const.mul continuous_snd)

/-- H `thm:dist_invar`, `itm:KHscale`: the spatial and height scaling
preserves the càdlàg dependence on drift. -/
theorem isCadlag_horizonScaledFamily (γ : PositiveTemperature) (α : ℝ)
    (F : HorizonPath) : IsCadlag (horizonScaledFamily γ α F) :=
  F.2.continuous_comp (continuous_tTransform γ α)

/-- H `thm:dist_invar`, `itm:KHscale`: positive affine reindexing
preserves right continuity and left limits of the same profile family. -/
theorem isCadlag_horizonReindexedFamily (γ : PositiveTemperature) (α : ℝ)
    (F : HorizonPath) : IsCadlag (horizonReindexedFamily γ α F) := by
  have ht : Continuous (fun l : ℝ => γ.1 * l + α) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hs : StrictMono (fun l : ℝ => γ.1 * l + α) :=
    fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h γ.2) α
  constructor
  · intro l
    -- Positive reindexing carries a right neighbourhood into a right neighbourhood.
    apply (F.2.isRightContinuous (γ.1 * l + α)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact hs hk
  · intro l
    -- The same left limit is taken at the reindexed drift.
    refine ⟨F.1.leftLim (γ.1 * l + α),
      (F.2.tendsto_nhdsLT_leftLim (γ.1 * l + α)).comp ?_⟩
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact hs hk

/-- H `sec:KPZH_cons_sec`: identical profile-family laws give identical
laws on the càdlàg carrier with its coordinate σ-field. -/
theorem identDistrib_horizonPath_of_profiles {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : Ω → HorizonPath) (Y : Ω' → HorizonPath)
    (mX : Measurable X) (mY : Measurable Y)
    (h : IdentDistrib (fun ω => (X ω).1) (fun ω => (Y ω).1) P Q) :
    IdentDistrib X Y P Q := by
  refine ⟨mX.aemeasurable, mY.aemeasurable, ?_⟩
  -- Pull each measurable path event back through the coordinate inclusion.
  apply Measure.ext
  intro S hS
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [← Measure.map_apply measurable_horizon_profiles hB,
    ← Measure.map_apply measurable_horizon_profiles hB,
    Measure.map_map measurable_horizon_profiles mX,
    Measure.map_map measurable_horizon_profiles mY]
  exact congrArg (fun M : Measure (ℝ → C(ℝ, ℝ)) => M B) h.map_eq

/-- H Theorem 2.11 (i) only, `itm:shinv`: spatial translation invariance
of the complete drift-indexed profile family under the coordinate σ-field. -/
theorem horizon_translation_invariance_provider (β : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib (horizonReanchorFamily a) (fun F : HorizonPath => F.1)
      μ μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have mr := (PathLaws.continuous_reanchorPath_provider a).measurable
  have mR : Measurable (horizonReanchorFamily a) :=
    Measurable.of_eval fun l => mr.comp (PathLaws.Cadlag.measurable_eval_provider l)
  apply identDistrib_of_ordered_tuples μ μ _ _ mR measurable_horizon_profiles
  intro n lam
  obtain ⟨P, hP, he⟩ := horizon_tuple_law β μ hμ lam
  let p := fun F : HorizonPath => PathLaws.WholeLine.unbundleProfiles
    (PathLaws.Cadlag.profileProjection lam.1 F)
  have mp : Measurable p :=
    PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable.comp
      (PathLaws.Cadlag.measurable_profileProjection_provider lam.1)
  change μ.map p = P.map (fun Y i => (Y i).1) at he
  -- Reanchor the finite queue law using the source's queue/Brownian diagram.
  have mt : Measurable (fun Z : Fin n → C(ℝ, ℝ) => fun i =>
      PathLaws.reanchorPath a (Z i)) :=
    Measurable.of_eval fun i => mr.comp (measurable_pi_apply i)
  refine ⟨(Measurable.of_eval fun i => mr.comp
    (PathLaws.Cadlag.measurable_eval_provider (lam.1 i))).aemeasurable,
    (measurable_horizon_tuple lam.1).aemeasurable, ?_⟩
  calc
    μ.map (fun F i => horizonReanchorFamily a F (lam.1 i)) =
        (μ.map p).map
          (fun Z i => PathLaws.reanchorPath a (Z i)) :=
      (Measure.map_map mt mp).symm
    _ = (P.map (fun Y i => (Y i).1)).map
          (fun Z i => PathLaws.reanchorPath a (Z i)) := by rw [he]
    _ = (P.map (reanchorPaths a)).map (fun Y i => (Y i).1) := by
      rw [Measure.map_map mt measurable_forget_pinning,
        Measure.map_map measurable_forget_pinning (reanchor_measurable_provider a n).2]
      rfl
    _ = P.map (fun Y i => (Y i).1) := by rw [mu_reanchor_provider β a lam P hP]
    _ = μ.map p := he.symm

/-- H `thm:dist_invar`, `itm:shinv`: translation invariance on
`HorizonPath`, with exactly the family in the coordinate-law statement. -/
theorem horizon_translation_invariance_path_provider (β : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib
      (fun F : HorizonPath => (⟨horizonReanchorFamily a F,
        isCadlag_horizonReanchorFamily a F⟩ : HorizonPath))
      id μ μ := by
  apply identDistrib_horizonPath_of_profiles μ μ _ _ ?_ measurable_id
    (horizon_translation_invariance_provider β a μ hμ)
  exact (Measurable.of_eval fun l =>
    (PathLaws.continuous_reanchorPath_provider a).measurable.comp
      (PathLaws.Cadlag.measurable_eval_provider l)).subtype_mk

/-- H Theorem 2.11 (ii) only, `itm:KHscale`: temperature, space and drift
scaling of the complete drift-indexed profile family. -/
theorem horizon_scaling_invariance_provider (β γ : PositiveTemperature) (α : ℝ)
    (μ ν : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (hν : is_kpz_horizon_law (temperatureProduct β γ) ν) :
    IdentDistrib (horizonScaledFamily γ α) (horizonReindexedFamily γ α)
      μ ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  have mt := (tTransform_measurable_provider γ α 0).1
  have mS : Measurable (horizonScaledFamily γ α) :=
    Measurable.of_eval fun l => mt.comp (PathLaws.Cadlag.measurable_eval_provider l)
  have mI : Measurable (horizonReindexedFamily γ α) :=
    Measurable.of_eval fun l => PathLaws.Cadlag.measurable_eval_provider (γ.1 * l + α)
  apply identDistrib_of_ordered_tuples μ ν _ _ mS mI
  intro n lam
  obtain ⟨P, hP, he⟩ := horizon_tuple_law β μ hμ lam
  obtain ⟨Q, hQ, hf⟩ := horizon_tuple_law (temperatureProduct β γ) ν hν
    (tTransformDrifts γ α lam)
  let p := fun F : HorizonPath => PathLaws.WholeLine.unbundleProfiles
    (PathLaws.Cadlag.profileProjection lam.1 F)
  have mp : Measurable p :=
    PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable.comp
      (PathLaws.Cadlag.measurable_profileProjection_provider lam.1)
  change μ.map p = P.map (fun Y i => (Y i).1) at he
  -- The deterministic scaling map commutes with the finite queue construction.
  have mT : Measurable (fun Z : Fin n → C(ℝ, ℝ) => fun i => tTransform γ α (Z i)) :=
    Measurable.of_eval fun i => mt.comp (measurable_pi_apply i)
  refine ⟨(Measurable.of_eval fun i => mt.comp
    (PathLaws.Cadlag.measurable_eval_provider (lam.1 i))).aemeasurable,
    (measurable_horizon_tuple (tTransformDrifts γ α lam).1).aemeasurable, ?_⟩
  calc
    μ.map (fun F i => horizonScaledFamily γ α F (lam.1 i)) =
        (μ.map p).map
          (fun Z i => tTransform γ α (Z i)) :=
      (Measure.map_map mT mp).symm
    _ = (P.map (fun Y i => (Y i).1)).map
          (fun Z i => tTransform γ α (Z i)) := by rw [he]
    _ = (P.map (tTransformPaths γ α)).map (fun Y i => (Y i).1) := by
      rw [Measure.map_map mT measurable_forget_pinning,
        Measure.map_map measurable_forget_pinning (tTransform_measurable_provider γ α n).2.2]
      rfl
    _ = Q.map (fun Y i => (Y i).1) := by rw [mu_tTransform_provider β γ α lam P Q hP hQ]
    _ = ν.map (fun F i => horizonReindexedFamily γ α F (lam.1 i)) := hf.symm

/-- H `thm:dist_invar`, `itm:KHscale`: scaling invariance on
`HorizonPath`, using the same scaled and reindexed families. -/
theorem horizon_scaling_invariance_path_provider (β γ : PositiveTemperature) (α : ℝ)
    (μ ν : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (hν : is_kpz_horizon_law (temperatureProduct β γ) ν) :
    IdentDistrib
      (fun F : HorizonPath => (⟨horizonScaledFamily γ α F,
        isCadlag_horizonScaledFamily γ α F⟩ : HorizonPath))
      (fun F : HorizonPath => (⟨horizonReindexedFamily γ α F,
        isCadlag_horizonReindexedFamily γ α F⟩ : HorizonPath)) μ ν := by
  apply identDistrib_horizonPath_of_profiles μ ν _ _ ?_ ?_
    (horizon_scaling_invariance_provider β γ α μ ν hμ hν)
  · exact (Measurable.of_eval fun l => (continuous_tTransform γ α).measurable.comp
      (PathLaws.Cadlag.measurable_eval_provider l)).subtype_mk
  · exact (Measurable.of_eval fun l =>
      PathLaws.Cadlag.measurable_eval_provider (γ.1 * l + α)).subtype_mk

/-- H Theorem 2.11 (iii) only, `itm:inc_stat`: adjacent profile differences
are stationary under a common deterministic shift of the ordered drifts. -/
theorem horizon_drift_increment_stationarity_provider (β : PositiveTemperature) (n : ℕ)
    (lam : OrderedDrifts (n + 1)) (lstar : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib (horizonDriftIncrements lam.1)
      (horizonDriftIncrements (fun i => lam.1 i + lstar))
      μ μ := by
  -- Set the spatial scale to one in (ii), then subtract adjacent profiles.
  have hscale := horizon_scaling_invariance_provider β unitTemperature lstar μ μ hμ
    (by simpa only [temperatureProduct_unit] using hμ)
  have md : Measurable (fun G : ℝ → C(ℝ, ℝ) => fun i : Fin n =>
      G (lam.1 i.succ) - G (lam.1 i.castSucc)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hd := hscale.comp md
  have he : (fun F : HorizonPath => fun i : Fin n =>
      horizonScaledFamily unitTemperature lstar F (lam.1 i.succ) -
        horizonScaledFamily unitTemperature lstar F (lam.1 i.castSucc)) =
      horizonDriftIncrements lam.1 := by
    funext F i
    apply ContinuousMap.ext
    intro x
    change (1 : ℝ)⁻¹ * F.1 (lam.1 i.succ) (1 ^ 2 * x) + lstar * x -
      ((1 : ℝ)⁻¹ * F.1 (lam.1 i.castSucc) (1 ^ 2 * x) + lstar * x) = _
    simp only [inv_one, one_pow, one_mul, add_sub_add_right_eq_sub]
    rfl
  have hf : (fun F : HorizonPath => fun i : Fin n =>
      horizonReindexedFamily unitTemperature lstar F (lam.1 i.succ) -
        horizonReindexedFamily unitTemperature lstar F (lam.1 i.castSucc)) =
      horizonDriftIncrements (fun i => lam.1 i + lstar) := by
    funext F i
    change F.1 (1 * lam.1 i.succ + lstar) -
      F.1 (1 * lam.1 i.castSucc + lstar) = _
    simp only [one_mul, horizonDriftIncrements]
  change IdentDistrib
    (fun F : HorizonPath => fun i : Fin n =>
      horizonScaledFamily unitTemperature lstar F (lam.1 i.succ) -
        horizonScaledFamily unitTemperature lstar F (lam.1 i.castSucc))
    (fun F : HorizonPath => fun i : Fin n =>
      horizonReindexedFamily unitTemperature lstar F (lam.1 i.succ) -
        horizonReindexedFamily unitTemperature lstar F (lam.1 i.castSucc)) μ μ at hd
  rwa [he, hf] at hd

end KPZHorizon
