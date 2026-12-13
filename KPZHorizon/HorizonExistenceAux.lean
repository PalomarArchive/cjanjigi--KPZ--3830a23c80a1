module

public import KPZHorizon.Horizon
public import KPZHorizon.Consistency
public import KPZHorizon.ConsistencyLaw
public import KPZHorizon.FiniteLawContinuityLimit
public import PathLaws.Extension.Provider.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

/-! # Rational projective construction for H `prop:KPZH_cons` -/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H, proof of `prop:KPZH_cons`: consistency and Kolmogorov extension
give the rational profile law, including its empty marginal. -/
theorem rational_horizon_law_exists_unique_provider (β : PositiveTemperature) :
    ∃! Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ)), is_rational_horizon_law β Q := by
  classical
  -- Choose each already established finite law in the increasing enumeration.
  choose μ hμ using fun A : Finset ℚ =>
    (mu_exists_unique_provider β A.card
      (rationalDrifts (A.orderEmbOfFin rfl) (A.orderEmbOfFin rfl).strictMono)).exists
  let P (A : Finset ℚ) : Measure (A → C(ℝ, ℝ)) :=
    (μ A).map (fun Y t => (Y ((A.orderIsoOfFin rfl).symm t)).1)
  have mP (A : Finset ℚ) : Measurable
      (fun Y : Fin A.card → PinnedPath => fun t : A =>
        (Y ((A.orderIsoOfFin rfl).symm t)).1) :=
    Measurable.of_eval fun t =>
      measurable_subtype_coe.comp (measurable_pi_apply _)
  let (A : Finset ℚ) : IsProbabilityMeasure (μ A) :=
    (mu_probability_supported_provider β _ _ (hμ A)).1
  let (A : Finset ℚ) : IsProbabilityMeasure (P A) :=
    (Measure.isProbabilityMeasure_map_iff (mP A).aemeasurable).mpr inferInstance
  -- Every increasing tuple in A is an ordered subvector of its enumeration.
  have hfinite (A : Finset ℚ) {k : ℕ} (a : Fin k → ℚ) (ha : StrictMono a)
      (hm : ∀ i, a i ∈ A) :
      ∃ ν : Measure (Fin k → PinnedPath), is_mu β (rationalDrifts a ha) ν ∧
        (P A).map (fun f i => f ⟨a i, hm i⟩) = ν.map (fun Y i => (Y i).1) := by
    let e := A.orderIsoOfFin rfl
    let j : Fin k ↪o Fin A.card := OrderEmbedding.ofStrictMono
      (fun i => e.symm ⟨a i, hm i⟩) (fun _ _ hij => e.symm.strictMono (ha hij))
    have hj (i : Fin k) : A.orderEmbOfFin rfl (j i) = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hm i⟩)
    have hd : subvectorDrifts
        (rationalDrifts (A.orderEmbOfFin rfl) (A.orderEmbOfFin rfl).strictMono) j =
        rationalDrifts a ha := by
      apply Subtype.ext
      funext i
      exact congrArg ((↑) : ℚ → ℝ) (hj i)
    refine ⟨(μ A).map (pathSubvector j), hd ▸ mu_subvector_provider β _ _ (hμ A) j, ?_⟩
    rw [Measure.map_map measurable_forget_pinning (measurable_pathSubvector j)]
    exact Measure.map_map
      (show Measurable (fun f : A → C(ℝ, ℝ) => fun i : Fin k => f ⟨a i, hm i⟩) from
        Measurable.of_eval fun i => measurable_pi_apply (⟨a i, hm i⟩ : A)) (mP A)
  -- Subvector consistency gives projectivity for arbitrary finite subsets.
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ℚ => C(ℝ, ℝ)) P := by
    intro A B hBA
    let e := B.orderIsoOfFin rfl
    let a : Fin B.card → ℚ := B.orderEmbOfFin rfl
    have ha : StrictMono a := (B.orderEmbOfFin rfl).strictMono
    obtain ⟨ν, hν, he⟩ := hfinite A a ha (fun i => hBA (B.orderEmbOfFin_mem rfl i))
    obtain ⟨ν', hν', he'⟩ := hfinite B a ha (fun i => B.orderEmbOfFin_mem rfl i)
    let t : (B → C(ℝ, ℝ)) → Fin B.card → C(ℝ, ℝ) := fun f i => f (e i)
    have mt : Measurable t := Measurable.of_eval fun i => measurable_pi_apply (e i)
    have et : MeasurableEmbedding t := mt.measurableEmbedding (by
      intro f g h
      funext b
      have hh : f (e (e.symm b)) = g (e (e.symm b)) := congrFun h (e.symm b)
      simpa only [e.apply_symm_apply] using hh)
    apply et.map_injective
    rw [Measure.map_map (μ := P A) mt (Finset.measurable_restrict₂ hBA)]
    change (P B).map t = (P A).map
      (fun (f : A → C(ℝ, ℝ)) (i : Fin B.card) =>
        f ⟨a i, hBA (B.orderEmbOfFin_mem rfl i)⟩)
    exact he'.trans ((congrArg (fun M => M.map (fun Y i => (Y i).1))
      (mu_unique β (rationalDrifts a ha) ν' ν hν' hν)).trans he.symm)
  obtain ⟨R, ⟨hR, hlim⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ℚ (fun _ => C(ℝ, ℝ)) P hproj
  let Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ)) := ⟨R, hR⟩
  -- Projecting the product limit recovers each prescribed increasing tuple.
  have hQ : is_rational_horizon_law β Q := by
    intro n a ha
    let A : Finset ℚ := Finset.univ.image a
    have hm (i : Fin n) : a i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨ν, hν, he⟩ := hfinite A a ha hm
    refine ⟨ν, hν, ?_⟩
    have ht : R.map (fun f i => f (a i)) = ν.map (fun Y i => (Y i).1) := by
      rw [← hlim A, Measure.map_map
        (show Measurable (fun f : A → C(ℝ, ℝ) => fun i : Fin n => f ⟨a i, hm i⟩) from
          Measurable.of_eval fun i => measurable_pi_apply (⟨a i, hm i⟩ : A))
        (Finset.measurable_restrict A)] at he
      exact he
    have hb := congrArg (fun M => M.map PathLaws.WholeLine.bundleProfiles) ht
    rw [Measure.map_map PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable
      (Measurable.of_eval fun i => measurable_pi_apply (a i)),
      Measure.map_map PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable
        measurable_forget_pinning] at hb
    exact hb
  exact ⟨Q, hQ, fun Q' hQ' => Subtype.ext (rational_horizon_law_unique β Q' Q hQ' hQ)⟩

namespace RationalHorizon

/-- H `prop:KPZH_cons`: locally uniform sample limits and
`lem:mubetaweak` identify the law of a real drift tuple. -/
theorem limit_tuple_law
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    {k : ℕ} (lam : OrderedDrifts k) (u : ℕ → Fin k → ℚ)
    (hu : ∀ i, Tendsto (fun N => (u N i : ℝ)) atTop (𝓝 (lam.1 i)))
    (G : PathLaws.Cadlag.MonotoneRationalProfiles → Fin k → C(ℝ, ℝ))
    (hconv : ∀ f i, Tendsto (fun N => f.1 (u N i)) atTop (𝓝 (G f i))) :
    ∃ μ : Measure (Fin k → PinnedPath), is_mu β lam μ ∧
      (QS : Measure _).map (fun f => PathLaws.WholeLine.bundleProfiles (G f)) =
        μ.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) := by
  classical
  let βN : ℕ → ℝ := fun _ => β.1
  let lamN : ℕ → Fin k → ℝ := fun N i => (u N i : ℝ)
  let V := ValidParameterIndices βN lamN
  let l : Filter V := Filter.comap Subtype.val atTop
  have : l.NeBot := valid_parameters_filter_neBot β lam βN lamN tendsto_const_nhds hu
  -- Restrict the approximating laws to the eventually ordered parameter domain.
  have hr (N : V) : StrictMono (u N.1) :=
    fun _ _ hij => Rat.cast_lt.mp (N.2.2 hij)
  choose νN hνN heN using fun N : V => hQ k (u N.1) (hr N)
  let PN (N : V) : ProbabilityMeasure (Fin k → PinnedPath) :=
    ⟨νN N, (mu_probability_supported_provider β _ _ (hνN N)).1⟩
  obtain ⟨μ, hμ, _⟩ := mu_exists_unique_provider β k lam
  let PM : ProbabilityMeasure (Fin k → PinnedPath) :=
    ⟨μ, (mu_probability_supported_provider β _ _ hμ).1⟩
  have hPN (N : V) : is_mu ⟨βN N.1, N.2.1⟩ ⟨lamN N.1, N.2.2⟩ (PN N) := hνN N
  have hw := (mu_weak_continuity_provider β lam βN lamN tendsto_const_nhds hu
    PN PM hPN hμ).2
  let X (N : V) (f : PathLaws.Cadlag.MonotoneRationalProfiles) :=
    PathLaws.WholeLine.bundleProfiles (fun i => f.1 (u N.1 i))
  let Z (f : PathLaws.Cadlag.MonotoneRationalProfiles) :=
    PathLaws.WholeLine.bundleProfiles (G f)
  have mX (N : V) : Measurable (X N) :=
    PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_subtype_coe)
  have mz : Measurable Z := by
    -- A fixed countable approximation also proves measurability of the limit.
    apply PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
    apply Measurable.of_eval
    intro i
    apply measurable_of_tendsto_metrizable
      (f := fun N (f : PathLaws.Cadlag.MonotoneRationalProfiles) => f.1 (u N i))
      (fun N => (measurable_pi_apply _).comp measurable_subtype_coe)
    exact tendsto_pi_nhds.mpr fun f => hconv f i
  have hz (f : PathLaws.Cadlag.MonotoneRationalProfiles) :
      Tendsto (fun N : V => X N f) l (𝓝 (Z f)) := by
    apply PathLaws.WholeLine.continuous_bundleProfiles_provider.continuousAt.tendsto.comp
    exact (tendsto_pi_nhds.mpr fun i => hconv f i).comp tendsto_comap
  -- Almost sure locally uniform convergence gives a second weak limit.
  have hd := (tendstoInDistribution_of_ae_tendsto
    (μ' := (QS : Measure _)) (fun N => (mX N).aemeasurable) mz.aemeasurable
      (Eventually.of_forall hz)).tendsto
  have he (N : V) : (QS : Measure _).map (X N) =
      (νN N).map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) := by
    have hh := heN N
    rw [← hQS, Measure.map_map
      (show Measurable (fun f : ℚ → C(ℝ, ℝ) =>
        PathLaws.WholeLine.bundleProfiles (fun i => f (u N.1 i))) from
        PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
          (Measurable.of_eval fun i => measurable_pi_apply _)) measurable_subtype_coe] at hh
    exact hh
  have heprob (N : V) :
      (PN N).map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) =
        (⟨(QS : Measure _).map (X N), inferInstance⟩ :
          ProbabilityMeasure C(ℝ, Fin k → ℝ)) := Subtype.ext (he N).symm
  have hw' := hw.congr' (Eventually.of_forall heprob)
  exact ⟨μ, hμ, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hd hw')⟩

/-- H `eqn:KPZHdef`: rational parameters also approach a real drift from below. -/
theorem rationalBelow_sequence (l : ℝ) :
    ∃ u : ℕ → ℚ, Tendsto u atTop (PathLaws.Cadlag.rationalBelow l) := by
  obtain ⟨u, _, hu, ht⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) l
  exact ⟨u, tendsto_comap_iff.mpr
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)⟩

/-- H `prop:KPZH_cons`: a locally uniform singleton limit of rational
profiles has the Brownian law at its limiting drift. -/
theorem limit_profile_law
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    (l : ℝ) (u : ℕ → ℚ)
    (hu : Tendsto (fun N => (u N : ℝ)) atTop (𝓝 l))
    (L : PathLaws.Cadlag.MonotoneRationalProfiles → C(ℝ, ℝ))
    (hlim : ∀ f, Tendsto (fun N => f.1 (u N)) atTop (𝓝 (L f))) :
    PathLaws.is_two_sided_brownian_with_drift L QS 1 l := by
  let lam : OrderedDrifts 1 := ⟨fun _ => l, fun i j hij => by
    exact False.elim (ne_of_lt hij (Subsingleton.elim i j))⟩
  have mL : Measurable L := by
    apply measurable_of_tendsto_metrizable
      (f := fun N (f : PathLaws.Cadlag.MonotoneRationalProfiles) => f.1 (u N))
      (fun N => (measurable_pi_apply _).comp measurable_subtype_coe)
    exact tendsto_pi_nhds.mpr hlim
  obtain ⟨μ, hμ, he⟩ := limit_tuple_law β Q hQ QS hQS lam
    (fun N _ => u N) (fun _ => hu) (fun f _ => L f) (fun f _ => hlim f)
  -- The one-coordinate finite queue law is its Brownian input law.
  let e : C(ℝ, Fin 1 → ℝ) → C(ℝ, ℝ) :=
    fun Z => PathLaws.WholeLine.unbundleProfiles Z 0
  have me : Measurable e := (measurable_pi_apply 0).comp
    PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
  have mZ : Measurable (fun f =>
      PathLaws.WholeLine.bundleProfiles (fun _ : Fin 1 => L f)) :=
    PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
      (Measurable.of_eval fun _ => mL)
  have mY : Measurable (fun Y : Fin 1 → PinnedPath =>
      PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) :=
    PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
      measurable_forget_pinning
  have he' := congrArg (fun M => M.map e) he
  rw [Measure.map_map me mZ, Measure.map_map me mY] at he'
  have hd : IdentDistrib L (fun Y : Fin 1 → PinnedPath => (Y 0).1)
      (QS : Measure _) μ :=
    ⟨mL.aemeasurable, (measurable_subtype_coe.comp (measurable_pi_apply 0)).aemeasurable, he'⟩
  exact PathLaws.brownian_drift_of_identDistrib (mu_singleton_brownian β lam μ hμ) hd.symm

/-- H `eqn:KPZHdef`: the rational right-limit profile has Brownian law
at each deterministic real drift, before general real finite laws are used. -/
theorem right_profile_law
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
    (hext : ∀ f, is_rational_horizon_extension f (ext f)) (l : ℝ) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun f => (ext f).1 l) QS 1 l := by
  obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence l
  exact limit_profile_law β Q hQ QS hQS l u
    ((tendsto_comap_iff.mp hu).mono_right nhdsWithin_le_nhds)
    (fun f => (ext f).1 l) (fun f => (hext f l).1.comp hu)

/-- H `eqn:KPZHdef`: the rational left-limit profile has Brownian law
at each deterministic real drift. -/
theorem left_profile_law
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
    (hext : ∀ f, is_rational_horizon_extension f (ext f)) (l : ℝ) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun f => horizonLeftProfile (ext f) l) QS 1 l := by
  obtain ⟨u, hu⟩ := rationalBelow_sequence l
  exact limit_profile_law β Q hQ QS hQS l u
    ((tendsto_comap_iff.mp hu).mono_right nhdsWithin_le_nhds)
    (fun f => horizonLeftProfile (ext f) l) (fun f => (hext f l).2.comp hu)

/-- H `mubetamont`: each original rational coordinate has its finite-law
Brownian marginal, also after restricting to the full-measure subtype. -/
theorem rational_profile_law (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ)))) (q : ℚ) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun f : PathLaws.Cadlag.MonotoneRationalProfiles => f.1 q) QS 1 (q : ℝ) := by
  have ha : StrictMono (fun _ : Fin 1 => q) := fun i j hij =>
    False.elim (ne_of_lt hij (Subsingleton.elim i j))
  obtain ⟨μ, hμ, he⟩ := rational_horizon_tuple_law β Q hQ (fun _ : Fin 1 => q) ha
  have hd : IdentDistrib (fun f : ℚ → C(ℝ, ℝ) => f q)
      (fun Y : Fin 1 → PinnedPath => (Y 0).1) Q μ := by
    refine ⟨(measurable_pi_apply q).aemeasurable,
      (measurable_subtype_coe.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hh := congrArg (fun M => M.map (fun Z : Fin 1 → C(ℝ, ℝ) => Z 0)) he
    rw [Measure.map_map (measurable_pi_apply 0)
      (show Measurable (fun f : ℚ → C(ℝ, ℝ) => fun _ : Fin 1 => f q) from
        Measurable.of_eval fun _ => measurable_pi_apply q),
      Measure.map_map (measurable_pi_apply 0) measurable_forget_pinning] at hh
    exact hh
  have hb := PathLaws.brownian_drift_of_identDistrib
    (mu_singleton_brownian β (rationalDrifts (fun _ : Fin 1 => q) ha) μ hμ) hd.symm
  rw [← hQS] at hb
  change PathLaws.is_two_sided_brownian_with_drift (fun f : ℚ → C(ℝ, ℝ) => f q)
    ((QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val) 1 (q : ℝ) at hb
  exact (brownian_map_iff (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles)
    (Subtype.val : PathLaws.Cadlag.MonotoneRationalProfiles → ℚ → C(ℝ, ℝ)) measurable_subtype_coe
    (fun f : ℚ → C(ℝ, ℝ) => f q) (measurable_pi_apply q) 1 (q : ℝ)).mp hb

/-- H `eqn:KPZHdef`: at a rational drift the two limiting profiles
bracket the original profile, and the left limit remains pinned. -/
theorem rational_limit_bounds (f : PathLaws.Cadlag.MonotoneRationalProfiles)
    (F : HorizonPath) (hF : is_rational_horizon_extension f F) (q : ℚ) :
    horizonLeftProfile F (q : ℝ) 0 = 0 ∧
      PathLaws.Cadlag.increment_le (horizonLeftProfile F (q : ℝ)) (f.1 q) ∧
      PathLaws.Cadlag.increment_le (f.1 q) (F.1 (q : ℝ)) := by
  obtain ⟨u, hu⟩ := PathLaws.Cadlag.rationalAbove_sequence (q : ℝ)
  obtain ⟨v, hv⟩ := rationalBelow_sequence (q : ℝ)
  have : (PathLaws.Cadlag.rationalAbove (q : ℝ)).NeBot := hu.neBot
  have : (PathLaws.Cadlag.rationalBelow (q : ℝ)).NeBot := hv.neBot
  have hpin (r : ℚ) : f.1 r 0 = 0 := f.2.1 r
  have hz : Tendsto (fun r : ℚ => f.1 r 0)
      (PathLaws.Cadlag.rationalBelow (q : ℝ)) (𝓝 0) := by
    simpa only [hpin] using (tendsto_const_nhds : Tendsto (fun _ : ℚ => (0 : ℝ))
      (PathLaws.Cadlag.rationalBelow (q : ℝ)) (𝓝 0))
  refine ⟨tendsto_nhds_unique
    (((continuous_eval_const 0).tendsto _).comp (hF (q : ℝ)).2) hz, ?_, ?_⟩
  · intro x y hxy
    apply le_of_tendsto
      ((((continuous_eval_const y).tendsto _).comp (hF (q : ℝ)).2).sub
        (((continuous_eval_const x).tendsto _).comp (hF (q : ℝ)).2))
    have hr : ∀ᶠ r : ℚ in PathLaws.Cadlag.rationalBelow (q : ℝ), (r : ℝ) < (q : ℝ) :=
      tendsto_comap.eventually self_mem_nhdsWithin
    filter_upwards [hr] with r hr
    exact f.2.2 r q (Rat.cast_le.mp hr.le) x y hxy
  · intro x y hxy
    apply ge_of_tendsto
      ((((continuous_eval_const y).tendsto _).comp (hF (q : ℝ)).1).sub
        (((continuous_eval_const x).tendsto _).comp (hF (q : ℝ)).1))
    have hr : ∀ᶠ r : ℚ in PathLaws.Cadlag.rationalAbove (q : ℝ), (q : ℝ) < (r : ℝ) :=
      tendsto_comap.eventually self_mem_nhdsWithin
    filter_upwards [hr] with r hr
    exact f.2.2 q r (Rat.cast_le.mp hr.le) x y hxy

/-- H `prop:KPZH_cons`: weak continuity identifies all real finite laws
of the measurable rational extension. -/
theorem extension_law
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
    (mext : Measurable ext)
    (hext : ∀ f, is_rational_horizon_extension f (ext f)) :
    is_kpz_horizon_law β ((QS : Measure _).map ext) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff mext.aemeasurable).mpr inferInstance, ?_⟩
  intro k lam
  choose u hu using fun i : Fin k => PathLaws.Cadlag.rationalAbove_sequence (lam.1 i)
  have hcast (i : Fin k) : Tendsto (fun N => (u i N : ℝ)) atTop (𝓝 (lam.1 i)) :=
    (tendsto_comap_iff.mp (hu i)).mono_right nhdsWithin_le_nhds
  obtain ⟨μ, hμ, he⟩ := limit_tuple_law β Q hQ QS hQS lam
    (fun N i => u i N) hcast (fun f i => (ext f).1 (lam.1 i))
      (fun f i => ((hext f (lam.1 i)).1).comp (hu i))
  refine ⟨μ, hμ, ?_⟩
  rw [Measure.map_map (PathLaws.Cadlag.measurable_profileProjection_provider lam.1) mext]
  exact he

/-- H `prop:KPZH_cons`, `eqn:KPZHdef`: for the same extension and
supported rational law, both one-sided Brownian laws give simultaneous
rational agreement; weak continuity then gives the real finite laws. -/
theorem extension_characterization
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles)
    (hQS : (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val =
      (Q : Measure (ℚ → C(ℝ, ℝ))))
    (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
    (mext : Measurable ext)
    (hext : ∀ f, is_rational_horizon_extension f (ext f) ∧
      PathLaws.Cadlag.pinned_profiles (ext f).1 ∧
      PathLaws.Cadlag.monotone_increments (ext f).1) :
    is_kpz_horizon_law β ((QS : Measure _).map ext) ∧
      (∀ᵐ f ∂(QS : Measure _), ∀ q : ℚ,
        (ext f).1 (q : ℝ) = f.1 q ∧ horizonLeftProfile (ext f) (q : ℝ) = f.1 q) ∧
      ∀ l : ℝ,
        PathLaws.is_two_sided_brownian_with_drift (fun f => (ext f).1 l) QS 1 l ∧
        PathLaws.is_two_sided_brownian_with_drift
          (fun f => horizonLeftProfile (ext f) l) QS 1 l := by
  -- First identify the two one-sided limits at each deterministic drift.
  have hright (l : ℝ) := right_profile_law β Q hQ QS hQS ext (fun f => (hext f).1) l
  have hleft (l : ℝ) := left_profile_law β Q hQ QS hQS ext (fun f => (hext f).1) l
  -- At each rational drift, equal Brownian laws and increment order force agreement.
  have hagree (q : ℚ) : ∀ᵐ f ∂(QS : Measure _),
      (ext f).1 (q : ℝ) = f.1 q ∧
        horizonLeftProfile (ext f) (q : ℝ) = f.1 q := by
    let O : PathLaws.Cadlag.MonotoneRationalProfiles → C(ℝ, ℝ) := fun f => f.1 q
    let R : PathLaws.Cadlag.MonotoneRationalProfiles → C(ℝ, ℝ) := fun f => (ext f).1 q
    let L : PathLaws.Cadlag.MonotoneRationalProfiles → C(ℝ, ℝ) :=
      fun f => horizonLeftProfile (ext f) q
    have hO := rational_profile_law β Q hQ QS hQS q
    have hOR := PathLaws.identDistrib_two_sided_brownian_with_drift_provider
      (QS : Measure _) (QS : Measure _) O R 1 (q : ℝ) hO (hright q)
    have hLO := PathLaws.identDistrib_two_sided_brownian_with_drift_provider
      (QS : Measure _) (QS : Measure _) L O 1 (q : ℝ) (hleft q) hO
    have hoR : O =ᵐ[(QS : Measure _)] R :=
      PathLaws.Cadlag.ae_eq_of_increment_le_of_map_eq_provider (QS : Measure _) O R
        hOR.aemeasurable_fst hOR.aemeasurable_snd
        (Eventually.of_forall fun f => ⟨f.2.1 q, (hext f).2.1 q⟩)
        (Eventually.of_forall fun f =>
          (rational_limit_bounds f (ext f) (hext f).1 q).2.2)
        hOR.map_eq
    have hlO : L =ᵐ[(QS : Measure _)] O :=
      PathLaws.Cadlag.ae_eq_of_increment_le_of_map_eq_provider (QS : Measure _) L O
        hLO.aemeasurable_fst hLO.aemeasurable_snd
        (Eventually.of_forall fun f =>
          ⟨(rational_limit_bounds f (ext f) (hext f).1 q).1, f.2.1 q⟩)
        (Eventually.of_forall fun f =>
          (rational_limit_bounds f (ext f) (hext f).1 q).2.1)
        hLO.map_eq
    exact (hoR.symm.and hlO)
  -- Countability makes rational agreement simultaneous before real finite laws.
  have hagree_all := ae_all_iff.mpr hagree
  have hP := extension_law β Q hQ QS hQS ext mext (fun f => (hext f).1)
  exact ⟨hP, hagree_all, fun l => ⟨hright l, hleft l⟩⟩

end RationalHorizon

end KPZHorizon
