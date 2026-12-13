module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZHorizon.Frozen.Horizon.RationalDrifts
public import KPZHorizon.Frozen.Horizon.IsRationalHorizonLaw
public import KPZHorizon.Frozen.Horizon.RationalHorizonDomain
public import KPZHorizon.Frozen.Horizon.RationalHorizonOrderEvent
public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZHorizon.Frozen.Horizon.IsRationalHorizonExtension
public import KPZHorizon.Frozen.Horizon.HorizonReanchorFamily
public import KPZHorizon.Frozen.Horizon.HorizonScaledFamily
public import KPZHorizon.Frozen.Horizon.HorizonReindexedFamily
public import KPZHorizon.Frozen.Horizon.HorizonDriftIncrements

public import KPZHorizon.FiniteLaw
public import PathLaws.Cadlag.Paths
public import PathLaws.Convergence.WholeLineProducts
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# KPZ horizon definitions and finite-marginal adapters

Source: H, Proposition 2.10 `prop:KPZH_cons`, `eqn:KPZHdef`,
`eqn:KHbig_mont`, and Theorem 2.11(i–iii).
Own definitions are copied verbatim from the panel-approved HORIZON statements.
Upstream definitions are imported from their merged modules.
The horizon law is not selected before existence and uniqueness are proved.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `sec:KPZH_cons_sec`: the profile-family inclusion is coordinate measurable. -/
theorem measurable_horizon_profiles : Measurable (fun F : HorizonPath => F.1) :=
  comap_measurable (fun F : HorizonPath => F.1)

/-- H `FY500`: finite tuples of profiles are measurable. -/
theorem measurable_horizon_tuple {ι : Type*} (t : ι → ℝ) :
    Measurable (fun F : HorizonPath => fun i => F.1 (t i)) :=
  Measurable.of_eval fun i => PathLaws.Cadlag.measurable_eval_provider (t i)

/-- H `FY500`: forgetting pinning in a finite path vector is measurable. -/
theorem measurable_forget_pinning {ι : Type*} :
    Measurable (fun Y : ι → PinnedPath => fun i => (Y i).1) :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

/-- H `FY500`: unbundling the approved vector-valued marginal gives its
equivalent tuple-valued law. -/
theorem horizon_tuple_law (β : PositiveTemperature) (P : Measure HorizonPath)
    (hP : is_kpz_horizon_law β P) {n : ℕ} (lam : OrderedDrifts n) :
    ∃ μ : Measure (Fin n → PinnedPath), is_mu β lam μ ∧
      P.map (fun F i => F.1 (lam.1 i)) = μ.map (fun Y i => (Y i).1) := by
  obtain ⟨μ, hμ, he⟩ := hP.2 n lam
  refine ⟨μ, hμ, ?_⟩
  -- The bundle and unbundle maps are inverse on continuous profile vectors.
  have h := congrArg (fun M => M.map PathLaws.WholeLine.unbundleProfiles) he
  rw [Measure.map_map PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
    (PathLaws.Cadlag.measurable_profileProjection_provider lam.1),
    Measure.map_map PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
      (show Measurable (fun Y : Fin n → PinnedPath =>
        PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) from
        PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
          measurable_forget_pinning)] at h
  exact h

/-- H `sec:KPZH_cons_sec`: ordered finite profile laws determine a whole
coordinate-measurable family, with the empty finite set included. -/
theorem identDistrib_of_ordered_tuples {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ → C(ℝ, ℝ)) (Y : Ω' → ℝ → C(ℝ, ℝ))
    (mX : Measurable X) (mY : Measurable Y)
    (h : ∀ (n : ℕ) (lam : OrderedDrifts n),
      IdentDistrib (fun ω i => X ω (lam.1 i)) (fun ω i => Y ω (lam.1 i)) P Q) :
    IdentDistrib X Y P Q := by
  classical
  refine ⟨mX.aemeasurable, mY.aemeasurable, ?_⟩
  let R (A : Finset ℝ) : Measure (A → C(ℝ, ℝ)) :=
    (P.map X).map A.restrict
  have hp : IsProjectiveLimit (P.map X) R := fun _ => rfl
  apply hp.unique
  intro A
  -- Sort each finite set; its increasing enumeration has the approved finite law.
  let e := A.orderIsoOfFin rfl
  let lam : OrderedDrifts A.card := ⟨A.orderEmbOfFin rfl, (A.orderEmbOfFin rfl).strictMono⟩
  have hm : Measurable (fun Z : Fin A.card → C(ℝ, ℝ) => fun t : A => Z (e.symm t)) :=
    Measurable.of_eval fun t => measurable_pi_apply (e.symm t)
  have he := ((h A.card lam).comp hm).map_eq
  have hx : (fun ω t => X ω (lam.1 (e.symm t))) =
      (fun ω (t : A) => X ω t.1) := by
    funext ω t
    exact congrArg (X ω) (congrArg Subtype.val (e.apply_symm_apply t))
  have hy : (fun ω t => Y ω (lam.1 (e.symm t))) =
      (fun ω (t : A) => Y ω t.1) := by
    funext ω t
    exact congrArg (Y ω) (congrArg Subtype.val (e.apply_symm_apply t))
  change P.map (fun ω t => X ω (lam.1 (e.symm t))) =
    Q.map (fun ω t => Y ω (lam.1 (e.symm t))) at he
  rw [hx, hy] at he
  change (Q.map Y).map A.restrict = (P.map X).map A.restrict
  rw [Measure.map_map (Finset.measurable_restrict A) mY,
    Measure.map_map (Finset.measurable_restrict A) mX]
  exact he.symm

/-- H `prop:KPZH_cons`: finite marginals alone give uniqueness of a horizon
law; existence is not needed for this implication. -/
theorem horizon_law_unique (β : PositiveTemperature) (P Q : Measure HorizonPath)
    (hP : is_kpz_horizon_law β P) (hQ : is_kpz_horizon_law β Q) : P = Q := by
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hQ.1
  have he := identDistrib_of_ordered_tuples P Q (fun F : HorizonPath => F.1)
    (fun F : HorizonPath => F.1) measurable_horizon_profiles measurable_horizon_profiles
    (fun n lam => by
      obtain ⟨μ, hμ, hp⟩ := horizon_tuple_law β P hP lam
      obtain ⟨ν, hν, hq⟩ := horizon_tuple_law β Q hQ lam
      exact ⟨(measurable_horizon_tuple lam.1).aemeasurable,
        (measurable_horizon_tuple lam.1).aemeasurable,
        hp.trans ((congrArg (fun M => M.map (fun Y i => (Y i).1))
          (mu_unique β lam μ ν hμ hν)).trans hq.symm)⟩)
  -- Pull back measurable sets through the defining coordinate inclusion.
  apply Measure.ext
  intro S hS
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [← Measure.map_apply measurable_horizon_profiles hB,
    ← Measure.map_apply measurable_horizon_profiles hB, he.map_eq]

/-- H `mubetamont`: continuous-profile strict order is determined by rational
spatial intervals, using weak order on the two exterior margins. -/
theorem profile_increment_lt_iff_rational (f g : C(ℝ, ℝ)) :
    increment_lt f g ↔ ∀ u v : ℚ, u < v →
      f v - f u < g v - g u := by
  exact continuous_increment_lt_iff_rational f.continuous g.continuous

/-- H `mubetamont`: strict increment order is measurable on unpinned profiles. -/
theorem measurableSet_profile_increment_lt :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ, ℝ) | increment_lt p.1 p.2} := by
  simp only [profile_increment_lt_iff_rational, Set.ofPred_forall]
  exact .iInter fun u => .iInter fun v => .iInter fun _ =>
    measurableSet_lt
      (((ContinuousMap.measurable_eval (v : ℝ)).comp measurable_fst).sub
        ((ContinuousMap.measurable_eval (u : ℝ)).comp measurable_fst))
      (((ContinuousMap.measurable_eval (v : ℝ)).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval (u : ℝ)).comp measurable_snd))

/-- H `mubetamont`: transfer the finite queue law's supported path properties
through a measurable tuple with that law. -/
theorem ae_tuple_property {Ω : Type*} [MeasurableSpace Ω]
    (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (P : Measure Ω) (X : Ω → Fin n → C(ℝ, ℝ)) (mX : Measurable X)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (he : P.map X = μ.map (fun Y i => (Y i).1))
    (S : Set (Fin n → C(ℝ, ℝ))) (hS : MeasurableSet S)
    (hs : ∀ Y ∈ xSpaceReal n, (fun i => (Y i).1) ∈ S) :
    ∀ᵐ ω ∂P, X ω ∈ S := by
  let : IsProbabilityMeasure μ := (mu_probability_supported_provider β lam μ hμ).1
  have hx : ∀ᵐ Y ∂μ, Y ∈ xSpaceReal n :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_xSpace_provider n Set.univ MeasurableSet.univ)).mpr
        (mu_probability_supported_provider β lam μ hμ).2
  have hy : ∀ᵐ Z ∂μ.map (fun Y i => (Y i).1), Z ∈ S :=
    (ae_map_iff measurable_forget_pinning.aemeasurable hS).mpr
      (hx.mono fun Y hY => hs Y hY)
  rw [← he] at hy
  exact ae_of_ae_map mX.aemeasurable hy

/-- H `itm:KPZHBM`: deterministic horizon coordinates have their Brownian law. -/
theorem horizon_brownian (β : PositiveTemperature) (P : Measure HorizonPath)
    (hP : is_kpz_horizon_law β P) (l : ℝ) :
    PathLaws.is_two_sided_brownian_with_drift (PathLaws.Cadlag.eval l) P 1 l := by
  let lam : OrderedDrifts 1 := ⟨fun _ => l, fun i j hij => by
    have he : i = j := Subsingleton.elim _ _
    exact False.elim (ne_of_lt hij he)⟩
  obtain ⟨μ, hμ, he⟩ := horizon_tuple_law β P hP lam
  have hi : IdentDistrib (PathLaws.Cadlag.eval l)
      (fun Y : Fin 1 → PinnedPath => (Y 0).1) P μ := by
    refine ⟨(PathLaws.Cadlag.measurable_eval_provider l).aemeasurable,
      (measurable_subtype_coe.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have he' := congrArg (fun M => M.map (fun Z : Fin 1 → C(ℝ, ℝ) => Z 0)) he
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_horizon_tuple lam.1),
      Measure.map_map (measurable_pi_apply 0) measurable_forget_pinning] at he'
    exact he'
  exact PathLaws.brownian_drift_of_identDistrib (mu_singleton_brownian β lam μ hμ) hi.symm

/-- H `mubetamont`: every tuple with the finite queue law is pinned. -/
theorem ae_tuple_pinned {Ω : Type*} [MeasurableSpace Ω]
    (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (P : Measure Ω) (X : Ω → Fin n → C(ℝ, ℝ)) (mX : Measurable X)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (he : P.map X = μ.map (fun Y i => (Y i).1)) :
    ∀ᵐ ω ∂P, ∀ i, X ω i 0 = 0 := by
  apply ae_tuple_property β lam P X mX μ hμ he
    {Z | ∀ i, Z i 0 = 0}
  · simp only [Set.ofPred_forall]
    exact .iInter fun i => measurableSet_eq_fun
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i)) measurable_const
  · exact fun Y _ i => (Y i).2

/-- H `mubetamont`: adjacent coordinates with the finite queue law have
strict increment order. -/
theorem ae_tuple_increment_lt {Ω : Type*} [MeasurableSpace Ω]
    (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (P : Measure Ω) (X : Ω → Fin n → C(ℝ, ℝ)) (mX : Measurable X)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (he : P.map X = μ.map (fun Y i => (Y i).1))
    (i j : Fin n) (hij : i.1 + 1 = j.1) :
    ∀ᵐ ω ∂P, increment_lt (X ω i) (X ω j) := by
  apply ae_tuple_property β lam P X mX μ hμ he
    {Z : Fin n → C(ℝ, ℝ) | increment_lt (Z i) (Z j)}
  · exact measurableSet_profile_increment_lt.preimage
      (show Measurable (fun Z : Fin n → C(ℝ, ℝ) => (Z i, Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · exact fun Y hY => hY.2 i j hij

/-- H `eqn:KHbig_mont`: càdlàg right continuity extends simultaneous
rational pinning and strict increment order to every real parameter. -/
theorem horizon_full_event_of_rational (F : HorizonPath)
    (hp : ∀ q : ℚ, F.1 (q : ℝ) 0 = 0)
    (ho : ∀ p q : ℚ, p < q → increment_lt (F.1 (p : ℝ)) (F.1 (q : ℝ))) :
    F ∈ horizon_full_event := by
  have hlim (l : ℝ) : Tendsto (fun q : ℚ => F.1 (q : ℝ))
      (PathLaws.Cadlag.rationalAbove l) (𝓝 (F.1 l)) :=
    (F.2.isRightContinuous l).tendsto.comp tendsto_comap
  have hpin (l : ℝ) : F.1 l 0 = 0 := by
    obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence l
    have hz : Tendsto (fun n => F.1 (u n : ℝ) 0) atTop (𝓝 0) := by
      simpa only [hp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ))
        atTop (𝓝 0))
    exact tendsto_nhds_unique
      (((continuous_eval_const 0).tendsto (F.1 l)).comp ((hlim l).comp hu)) hz
  have hw (l k : ℝ) (hlk : l < k) :
      PathLaws.Cadlag.increment_le (F.1 l) (F.1 k) := by
    obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence l
    obtain ⟨v, hv⟩ := PathLaws.Cadlag.rationalAbove_sequence k
    have hlu := (hlim l).comp hu
    have hkv := (hlim k).comp hv
    have huc : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 l) :=
      (tendsto_comap_iff.mp hu).mono_right nhdsWithin_le_nhds
    have hvc : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 k) :=
      (tendsto_comap_iff.mp hv).mono_right nhdsWithin_le_nhds
    intro x y hxy
    rcases hxy.eq_or_lt with heq | hlt
    · simp only [heq, sub_self, le_refl]
    · -- Pass the rational increment inequalities through the locally uniform limits.
      apply le_of_tendsto_of_tendsto
        ((((continuous_eval_const y).tendsto _).comp hlu).sub
          (((continuous_eval_const x).tendsto _).comp hlu))
        ((((continuous_eval_const y).tendsto _).comp hkv).sub
          (((continuous_eval_const x).tendsto _).comp hkv))
      filter_upwards [huc.eventually_lt hvc hlk] with n hn
      exact (ho (u n) (v n) (Rat.cast_lt.mp hn) x y hlt).le
  refine ⟨hpin, ?_⟩
  intro l k hlk
  -- Insert two rational drifts between the real drifts, as in KHbig_mont.
  obtain ⟨p, hlp, hpk⟩ := exists_rat_btwn hlk
  obtain ⟨q, hpq, hqk⟩ := exists_rat_btwn hpk
  intro x y hxy
  have ha := hw l p hlp x y hxy.le
  have hb := ho p q (Rat.cast_lt.mp hpq) x y hxy
  have hc := hw q k hqk x y hxy.le
  change F.1 l y - F.1 l x < F.1 k y - F.1 k x
  change F.1 (p : ℝ) y - F.1 (p : ℝ) x <
    F.1 (q : ℝ) y - F.1 (q : ℝ) x at hb
  linarith only [ha, hb, hc]

/-- H `prop:KPZH_cons`: the simultaneous real pinning/order event has
a countable description on the càdlàg carrier. -/
theorem horizon_full_event_iff_rational (F : HorizonPath) :
    F ∈ horizon_full_event ↔
      (∀ q : ℚ, F.1 (q : ℝ) 0 = 0) ∧
      ∀ p q : ℚ, p < q → increment_lt (F.1 (p : ℝ)) (F.1 (q : ℝ)) := by
  exact ⟨fun h => ⟨fun q => h.1 q, fun p q hpq => h.2 p q (Rat.cast_lt.mpr hpq)⟩,
    fun h => horizon_full_event_of_rational F h.1 h.2⟩

/-- H `prop:KPZH_cons`: the full simultaneous path event is measurable. -/
theorem measurableSet_horizon_full_event : MeasurableSet horizon_full_event := by
  have he : horizon_full_event = {F : HorizonPath |
      (∀ q : ℚ, F.1 (q : ℝ) 0 = 0) ∧
        ∀ p q : ℚ, p < q → increment_lt (F.1 (p : ℝ)) (F.1 (q : ℝ))} :=
    Set.ext fun F => horizon_full_event_iff_rational F
  rw [he]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (.iInter fun q => ?_)
    (.iInter fun p => .iInter fun q => .iInter fun _ => ?_)
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp
      (PathLaws.Cadlag.measurable_eval_provider (q : ℝ))) measurable_const
  · exact measurableSet_profile_increment_lt.preimage
      ((PathLaws.Cadlag.measurable_eval_provider (p : ℝ)).prodMk
        (PathLaws.Cadlag.measurable_eval_provider (q : ℝ)))

/-- H `eqn:KPZHdef`: the merged deterministic extension theorem gives a
measurable map on the pinning/order subtype, with both locally uniform limits. -/
theorem measurable_rational_horizon_extension :
    ∃ ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath,
      Measurable ext ∧ ∀ f,
        is_rational_horizon_extension f (ext f) ∧
          PathLaws.Cadlag.pinned_profiles (ext f).1 ∧
          PathLaws.Cadlag.monotone_increments (ext f).1 := by
  obtain ⟨ext, hm, _⟩ := PathLaws.Cadlag.existsUnique_measurable_cadlag_extension_provider
  refine ⟨ext, hm.1, ?_⟩
  intro f
  obtain ⟨G, hG, _⟩ := PathLaws.Cadlag.existsUnique_cadlag_extension_provider
    f.1 f.2.1 f.2.2
  -- Identify the measurable realization with the extension carrying all path properties.
  have he : ext f = G := by
    apply Subtype.ext
    funext l
    obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence l
    have := hu.neBot
    exact tendsto_nhds_unique (hm.2 f l) (hG.1 l)
  rw [← he] at hG
  refine ⟨fun l => ⟨hm.2 f l, ?_⟩, hG.2.1, hG.2.2.1⟩
  -- The constructed left profile is the actual left limit of the càdlàg path.
  obtain ⟨L, hL⟩ := hG.2.2.2.2 l
  have hleft : L = horizonLeftProfile (ext f) l :=
    tendsto_nhds_unique hL.2.2.1 ((ext f).2.tendsto_nhdsLT_leftLim l)
  exact hleft ▸ hL.2.1

end KPZHorizon
