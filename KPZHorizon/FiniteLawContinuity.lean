module

public import KPZHorizon.Frozen.FiniteLawContinuity.ValidParameterIndices

public import KPZHorizon.Consistency
public import KPZHorizon.FiniteLawContinuityAux
public import PathLaws.Convergence.WholeLineProducts
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

/-! # Parameter-domain facts for the finite KPZ horizon laws

H, arXiv:2309.17276v3, Lemma 2.5, `lem:mubetaweak`.
KH-E19 restricts the sequence to its eventual positive, ordered domain.
The proof first couples finite evaluations; Brownian marginal tightness then
identifies the whole-line weak limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `lem:mubetaweak`, KH-E19: convergence to valid limiting parameters
implies that all sufficiently late temperatures and drift vectors are valid. -/
theorem eventually_valid_parameters {k : ℕ} (β : PositiveTemperature)
    (lam : OrderedDrifts k) (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i))) :
    ∀ᶠ N in atTop, 0 < βN N ∧ StrictMono (lamN N) := by
  -- Every one of the finitely many strict drift inequalities persists eventually.
  have horder : ∀ᶠ N in atTop, ∀ i j : Fin k, i < j → lamN N i < lamN N j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases hij : i < j
      · exact ((hlam i).eventually_lt (hlam j) (lam.2 hij)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hβ.eventually_const_lt β.2, horder] with N hpos hord
  exact ⟨hpos, hord⟩

/-- H `lem:mubetaweak`, KH-E19: the filter through valid indices is
nontrivial, since the valid locus contains a tail of the natural numbers. -/
theorem valid_parameters_filter_neBot {k : ℕ} (β : PositiveTemperature)
    (lam : OrderedDrifts k) (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i))) :
    (Filter.comap (Subtype.val : ValidParameterIndices βN lamN → ℕ) atTop).NeBot := by
  -- Eventual validity identifies a cofinal range for the subtype inclusion.
  apply Filter.NeBot.comap_of_range_mem inferInstance
  filter_upwards [eventually_valid_parameters β lam βN lamN hβ hlam] with N hN
  exact ⟨⟨N, hN⟩, rfl⟩

/-- H `lem:mubetaweak`: applying the right-nested convergence argument
to each input prefix gives simultaneous finite spatial evaluation convergence. -/
theorem tendsto_script_d_of_drift_coupling {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k : ℕ}
    (β : PositiveTemperature) (βN : ι → PositiveTemperature)
    (lam : OrderedDrifts k) (lamN : ι → OrderedDrifts k)
    (Y η : Fin k → PinnedPath) (YN ηN : ι → Fin k → PinnedPath)
    (hY : ∀ i, has_left_slope (Y i) (lam.1 i))
    (hβ : Tendsto (fun N => (βN N).1) l (𝓝 β.1))
    (hlam : ∀ i, Tendsto (fun N => (lamN N).1 i) l (𝓝 (lam.1 i)))
    (hcoupling : ∀ N i x, YN N i x = Y i x + ((lamN N).1 i - lam.1 i) * x)
    (hη : is_script_d β Y η) (hηN : ∀ N, is_script_d (βN N) (YN N) (ηN N))
    (A : Finset ℝ) :
    Tendsto (fun N => fun x : A => fun i => ηN N i x.1) l
      (𝓝 (fun x : A => fun i => η i x.1)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro i
  -- A profile uses exactly the prefix ending at its own drift coordinate.
  let j : Fin (i.1 + 1) → Fin k :=
    fun q => ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.succ_le_of_lt i.2)⟩
  exact tendsto_d_iterate_of_drift_coupling β βN (fun q => lam.1 (j q))
    (fun N q => (lamN N).1 (j q)) (pathPrefix Y i) (fun N => pathPrefix (YN N) i)
    (η i) (fun N => ηN N i) (fun q => hY (j q))
    (fun _ _ h => lam.2 h) (fun N _ _ h => (lamN N).2 h) hβ
    (fun q => hlam (j q)) (fun N q z => hcoupling N (j q) z)
    (hη i) (fun N => hηN N i) x.1

/-- H `lem:mubetaweak`: coordinatewise deterministic drift shifts are
measurable on the pinned continuous-path product. -/
theorem measurable_add_coordinate_drifts {k : ℕ} (c : Fin k → ℝ) :
    Measurable (fun Y : Fin k → PinnedPath => fun i => addDriftPinned (c i) (Y i)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact ((ContinuousMap.measurable_eval x).comp
    (measurable_subtype_coe.comp (measurable_pi_apply i))).add measurable_const

/-- H `lem:mubetaweak`: changing each independent Brownian input by its
own deterministic linear drift produces the required product input law. -/
theorem is_nu_add_coordinate_drifts {k : ℕ} (lam lam' : OrderedDrifts k)
    (ν : Measure (Fin k → PinnedPath)) (hν : is_nu lam ν) :
    is_nu lam' (ν.map (fun Y i => addDriftPinned (lam'.1 i - lam.1 i) (Y i))) := by
  let : IsProbabilityMeasure ν := hν.1
  let T : (Fin k → PinnedPath) → Fin k → PinnedPath :=
    fun Y i => addDriftPinned (lam'.1 i - lam.1 i) (Y i)
  have mT : Measurable T := measurable_add_coordinate_drifts _
  have mc (i : Fin k) : Measurable (fun Y : Fin k → PinnedPath => (Y i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff mT.aemeasurable).mpr inferInstance,
    (indep_map_iff ν T mT _ mc).mpr ?_, fun i => ?_⟩
  · -- Deterministic transformations of separate coordinates preserve independence.
    have hi := hν.2.1.comp
      (fun i f => f + PathLaws.linearDriftPath (lam'.1 i - lam.1 i))
      (fun _ => measurable_id.add_const _)
    exact hi
  · apply (brownian_map_iff ν T mT _ (mc i) 1 (lam'.1 i)).mpr
    refine ⟨zero_lt_one, ?_⟩
    -- Subtracting the new drift leaves exactly the original centered Brownian path.
    apply (hν.2.2 i).2.congr_paths
    exact Eventually.of_forall fun Y => by
      ext x
      change (Real.sqrt 1)⁻¹ * (Y i x - lam.1 i * x) =
        (Real.sqrt 1)⁻¹ * (Y i x + (lam'.1 i - lam.1 i) * x - lam'.1 i * x)
      ring

/-- H `lem:mubetaweak`: the finite spatial evaluation laws converge under
converging valid parameters. This is the dominated-convergence portion of the
source proof, before its Brownian-marginal tightness argument. -/
theorem mu_finite_evaluation_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k : ℕ}
    (β : PositiveTemperature) (βN : ι → PositiveTemperature)
    (lam : OrderedDrifts k) (lamN : ι → OrderedDrifts k)
    (hβ : Tendsto (fun N => (βN N).1) l (𝓝 β.1))
    (hlam : ∀ i, Tendsto (fun N => (lamN N).1 i) l (𝓝 (lam.1 i)))
    (μN : ι → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N, is_mu (βN N) (lamN N) (μN N)) (hμ : is_mu β lam μ)
    (A : Finset ℝ) :
    Tendsto (fun N => (μN N).map (fun Y => fun x : A => fun i => Y i x.1)) l
      (𝓝 (μ.map (fun Y => fun x : A => fun i => Y i x.1))) := by
  classical
  obtain ⟨ν, hν, _⟩ := nu_exists_unique_provider k lam
  let : IsProbabilityMeasure ν := hν.1
  -- Use the common full event of the exact deterministic input slopes.
  let S : Set (Fin k → PinnedPath) := {Y | ∀ i, has_left_slope (Y i) (lam.1 i)}
  have mS : MeasurableSet S := by
    have he : S = ⋂ i : Fin k,
        {Y : Fin k → PinnedPath | has_left_slope (Y i) (lam.1 i)} := by
      ext Y
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_has_left_slope_provider.preimage
      (f := fun Y : Fin k → PinnedPath => (Y i, lam.1 i))
      ((measurable_pi_apply i).prodMk measurable_const)
  obtain ⟨P, hP, hmap⟩ := supported_subtype_law ν S mS (nu_supported_provider lam ν hν).1
  let : IsProbabilityMeasure P := hP
  let T : S → ySpaceReal k := fun Y =>
    ⟨Y.1, lam.1, fun i => ⟨Set.mem_univ _, Y.2 i⟩, lam.2⟩
  have mT : Measurable T := measurable_subtype_coe.subtype_mk
  have hshift (N : ι) (Y : S) (i : Fin k) :
      has_left_slope (addDriftPinned ((lamN N).1 i - lam.1 i) (Y.1 i)) ((lamN N).1 i) := by
    change has_left_slope (fun x => Y.1 i x + ((lamN N).1 i - lam.1 i) * x)
      ((lamN N).1 i)
    convert has_left_slope_add_linear (Y.1 i) (lam.1 i)
      ((lamN N).1 i - lam.1 i) (Y.2 i) using 1
    ring
  let TN : ι → S → ySpaceReal k := fun N Y =>
    ⟨fun i => addDriftPinned ((lamN N).1 i - lam.1 i) (Y.1 i),
      (lamN N).1, fun i => ⟨Set.mem_univ _, hshift N Y i⟩, (lamN N).2⟩
  have mTN (N : ι) : Measurable (TN N) :=
    ((measurable_add_coordinate_drifts _).comp measurable_subtype_coe).subtype_mk
  -- Realize every queue only on its actual ordered-slope domain.
  obtain ⟨F, hF, mF⟩ := script_d_map_measurable_provider β k Set.univ MeasurableSet.univ
  have hmaps (N : ι) :=
    script_d_map_measurable_provider (βN N) k Set.univ MeasurableSet.univ
  choose FN hFN mFN using hmaps
  let H : S → Fin k → PinnedPath := fun Y => (F (T Y)).1
  let HN : ι → S → Fin k → PinnedPath := fun N Y => (FN N (TN N Y)).1
  have mH : Measurable H := measurable_subtype_coe.comp (mF.comp mT)
  have mHN (N : ι) : Measurable (HN N) :=
    measurable_subtype_coe.comp ((mFN N).comp (mTN N))
  have hlaw : P.map H = μ := by
    apply mu_unique β lam _ _ _ hμ
    apply is_mu_of_measurable_realization β lam P (fun Y : S => Y.1) H
      measurable_subtype_coe (fun Y => (T Y).2) (fun Y => hF (T Y))
    exact hmap.symm ▸ hν
  have hlawN (N : ι) : P.map (HN N) = μN N := by
    have hνN : is_nu (lamN N) (P.map (fun Y : S => (TN N Y).1)) := by
      have he : P.map (fun Y : S => (TN N Y).1) =
          ν.map (fun Y i => addDriftPinned ((lamN N).1 i - lam.1 i) (Y i)) := by
        rw [← hmap, Measure.map_map (measurable_add_coordinate_drifts _) measurable_subtype_coe]
        rfl
      rw [he]
      exact is_nu_add_coordinate_drifts lam (lamN N) ν hν
    apply mu_unique (βN N) (lamN N) _ _ _ (hμN N)
    exact is_mu_of_measurable_realization (βN N) (lamN N) P
      (fun Y => (TN N Y).1) (HN N) (measurable_subtype_coe.comp (mTN N))
      (fun Y => (TN N Y).2) (fun Y => hFN N (TN N Y)) hνN
  -- Pathwise finite evaluations converge by the guarded simplex argument.
  let e : (Fin k → PinnedPath) → (A → Fin k → ℝ) := fun Y x i => Y i x.1
  have me : Measurable e := Measurable.of_eval fun x => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval x.1).comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hconv (Y : S) : Tendsto (fun N => e (HN N Y)) l (𝓝 (e (H Y))) :=
    tendsto_script_d_of_drift_coupling β βN lam lamN Y.1 (H Y)
      (fun N => (TN N Y).1) (fun N => HN N Y) Y.2 hβ hlam
      (fun _ _ _ => rfl) (hF (T Y)) (fun N => hFN N (TN N Y)) A
  have hd := tendstoInDistribution_of_ae_tendsto (μ' := P)
    (fun N => (me.comp (mHN N)).aemeasurable) (me.comp mH).aemeasurable
    (Eventually.of_forall hconv)
  -- Uniqueness of each finite law identifies the coupled pushforwards with μ_N and μ.
  have heN (N : ι) : P.map (e ∘ HN N) = (μN N).toMeasure.map e := by
    rw [← hlawN N, Measure.map_map me (mHN N)]
  have he : P.map (e ∘ H) = μ.toMeasure.map e := by
    rw [← hlaw, Measure.map_map me mH]
  have hprobN (N : ι) : (⟨P.map (e ∘ HN N), inferInstance⟩ : ProbabilityMeasure _) =
      (μN N).map e := Subtype.ext (heN N)
  have hprob : (⟨P.map (e ∘ H), inferInstance⟩ : ProbabilityMeasure _) = μ.map e :=
    Subtype.ext he
  simpa only [hprobN, hprob] using hd.tendsto

/-- H `lem:mubetaweak`, KH-E19: eventual validity and finite spatial
evaluation convergence for precisely the subtype-indexed laws in Lemma 2.5. -/
theorem mu_finite_evaluation_tendsto_valid_parameters {k : ℕ}
    (β : PositiveTemperature) (lam : OrderedDrifts k)
    (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i)))
    (μN : ValidParameterIndices βN lamN → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N : ValidParameterIndices βN lamN,
      is_mu ⟨βN N.1, N.2.1⟩ ⟨lamN N.1, N.2.2⟩ (μN N))
    (hμ : is_mu β lam μ) :
    (∀ᶠ N in atTop, 0 < βN N ∧ StrictMono (lamN N)) ∧
      ∀ A : Finset ℝ,
        Tendsto (fun N => (μN N).map (fun Y => fun x : A => fun i => Y i x.1))
          (Filter.comap (Subtype.val : ValidParameterIndices βN lamN → ℕ) atTop)
          (𝓝 (μ.map (fun Y => fun x : A => fun i => Y i x.1))) := by
  refine ⟨eventually_valid_parameters β lam βN lamN hβ hlam, fun A => ?_⟩
  -- Restrict the converging parameters to the actual valid-index filter.
  have hv : Tendsto (Subtype.val : ValidParameterIndices βN lamN → ℕ)
      (Filter.comap Subtype.val atTop) atTop := tendsto_comap
  exact mu_finite_evaluation_tendsto β
    (fun N : ValidParameterIndices βN lamN => ⟨βN N.1, N.2.1⟩) lam
    (fun N : ValidParameterIndices βN lamN => ⟨lamN N.1, N.2.2⟩)
    (hβ.comp (f := Subtype.val) hv)
    (fun i => (hlam i).comp (f := Subtype.val) hv) μN μ hμN hμ A

end KPZHorizon
