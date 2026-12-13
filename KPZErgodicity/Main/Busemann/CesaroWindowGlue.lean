module

public import KPZErgodicity.Main.Busemann.ExtendedSpace
import PathLaws.Extension.Provider.KolmogorovExtension
import Mathlib

/-! Compatible actual future windows, following `compatible_windows_homeomorph`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] (D : Set ℝ)

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- The integer exhaustion in `compatible_windows_homeomorph` reverses index order. -/
theorem cut_le {n m : ℕ} (h : n ≤ m) : -(m : ℝ) ≤ -(n : ℝ) :=
  neg_le_neg (Nat.cast_le.mpr h)

private theorem restriction_continuous (T R : ℝ) (h : T ≤ R) :
    Continuous (finiteStartLawRestriction (Ω := Ω) D T R h) := by
  -- Restrict each field by compact-open precomposition and preserve the base.
  apply continuous_fst.prodMk
  apply continuous_pi
  intro lam
  let f : C(BrownianFuturePoint R × BrownianFuturePoint R, BrownianFuturePoint T × BrownianFuturePoint T) := ⟨fun q => ((⟨q.1.1.1, h.trans q.1.1.2⟩, q.1.2), (⟨q.2.1.1, h.trans q.2.1.2⟩, q.2.2)), by fun_prop⟩
  change Continuous (fun p : FiniteStartLawSpace Ω D T => (p.2 lam).comp f)
  exact (ContinuousMap.continuous_precomp f).comp ((continuous_apply lam).comp continuous_snd)

private theorem future_continuous (T : ℝ) :
    Continuous (extendedFutureRestriction (Ω := Ω) D T) := by
  -- Evaluate each slope coordinate and precompose with the inclusion of endpoints.
  apply continuous_fst.prodMk
  apply continuous_pi
  intro lam
  let f : C(BrownianFuturePoint T × BrownianFuturePoint T, (ℝ × ℝ) × (ℝ × ℝ)) := ⟨fun q => ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2)), by fun_prop⟩
  change Continuous (fun p : ExtendedSpace Ω D => (p.2 lam).comp f)
  exact (ContinuousMap.continuous_precomp f).comp ((continuous_apply lam).comp continuous_snd)

/-- The compatible-window subtype of `compatible_windows_homeomorph` for actual windows. -/
abbrev ActualCompatibleWindows :=
  {p : ∀ n : ℕ, FiniteStartLawSpace Ω D (-(n : ℝ)) //
    ∀ n, finiteStartLawRestriction D _ _ (cut_le (Nat.le_succ n)) (p (n+1)) = p n}

private theorem compatible_closed [T2Space Ω] :
    IsClosed {p : ∀ n : ℕ, FiniteStartLawSpace Ω D (-(n : ℝ)) |
      ∀ n, finiteStartLawRestriction D _ _ (cut_le (Nat.le_succ n)) (p (n+1)) = p n} := by
  -- The compatibility equations are closed equalizers of continuous maps.
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    ((restriction_continuous D _ _ _).comp (continuous_apply (n+1))) (continuous_apply n)

private def restriction (p : ExtendedSpace Ω D) : ActualCompatibleWindows (Ω := Ω) D :=
  ⟨fun n => extendedFutureRestriction D (-(n : ℝ)) p, fun _ => rfl⟩

omit [TopologicalSpace Ω] in
private theorem compatible_restrict (p : ActualCompatibleWindows (Ω := Ω) D)
    {n m : ℕ} (h : n ≤ m) :
    finiteStartLawRestriction D _ _ (cut_le h) (p.1 m) = p.1 n := by
  -- Compose adjacent restrictions along the integer exhaustion.
  induction m, h using Nat.le_induction with
  | base =>
    apply Prod.ext
    · rfl
    · funext lam; ext q; rfl
  | succ m h ih => rw [← ih, ← p.2 m]; rfl

omit [TopologicalSpace Ω] in
private theorem base_eq (p : ActualCompatibleWindows (Ω := Ω) D) (n : ℕ) :
    (p.1 n).1 = (p.1 0).1 := by
  exact congrArg Prod.fst (compatible_restrict D p (Nat.zero_le n))

omit [TopologicalSpace Ω] in
private theorem value_eq (p : ActualCompatibleWindows (Ω := Ω) D) (lam : D) (n m : ℕ)
    (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hn : -(n : ℝ) ≤ q.1.1 ∧ -(n : ℝ) ≤ q.2.1)
    (hm : -(m : ℝ) ≤ q.1.1 ∧ -(m : ℝ) ≤ q.2.1) :
    (p.1 n).2 lam ((⟨q.1.1, hn.1⟩, q.1.2), (⟨q.2.1, hn.2⟩, q.2.2)) =
    (p.1 m).2 lam ((⟨q.1.1, hm.1⟩, q.1.2), (⟨q.2.1, hm.2⟩, q.2.2)) := by
  -- Compare both evaluations in whichever window is earlier.
  rcases le_total n m with h | h
  · exact (congrArg (fun z => z.2 lam ((⟨q.1.1, hn.1⟩, q.1.2),
      (⟨q.2.1, hn.2⟩, q.2.2))) (compatible_restrict D p h)).symm
  · exact congrArg (fun z => z.2 lam ((⟨q.1.1, hm.1⟩, q.1.2),
      (⟨q.2.1, hm.2⟩, q.2.2))) (compatible_restrict D p h)

private def cover (n : ℕ) : Set (ActualCompatibleWindows (Ω := Ω) D × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  {z | -(n : ℝ) ≤ z.2.1.1 ∧ -(n : ℝ) ≤ z.2.2.1}

private def localField (lam : D) (n : ℕ) : C(cover (Ω := Ω) D n, ℝ) where
  toFun z := (z.1.1.1 n).2 lam ((⟨z.1.2.1.1, z.2.1⟩, z.1.2.1.2),
    (⟨z.1.2.2.1, z.2.2⟩, z.1.2.2.2))
  continuous_toFun := by
    -- Evaluation is jointly continuous on each locally compact window.
    have hf : Continuous (fun z : cover (Ω := Ω) D n => (z.1.1.1 n).2 lam) :=
      (continuous_apply lam).comp (continuous_snd.comp ((continuous_apply n).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
    have hx : Continuous (fun z : cover (Ω := Ω) D n =>
        (((⟨z.1.2.1.1, z.2.1⟩, z.1.2.1.2),
          (⟨z.1.2.2.1, z.2.2⟩, z.1.2.2.2)) : BrownianFuturePoint (-(n : ℝ)) × BrownianFuturePoint (-(n : ℝ)))) := by fun_prop
    exact continuous_eval.comp (hf.prodMk hx)

private theorem cover_nhds (z : ActualCompatibleWindows (Ω := Ω) D × ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∃ n, cover D n ∈ nhds z := by
  -- Choose a cutoff strictly below both time endpoints.
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-z.2.1.1) (-z.2.2.1))
  have hs : -(n : ℝ) < z.2.1.1 := by linarith [le_max_left (-z.2.1.1) (-z.2.2.1)]
  have ht : -(n : ℝ) < z.2.2.1 := by linarith [le_max_right (-z.2.1.1) (-z.2.2.1)]
  exact ⟨n, Filter.mem_of_superset
    (IsOpen.mem_nhds ((isOpen_lt continuous_const
      (show Continuous (fun z : ActualCompatibleWindows (Ω := Ω) D × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.1.1) by fun_prop)).inter
      (isOpen_lt continuous_const
      (show Continuous (fun z : ActualCompatibleWindows (Ω := Ω) D × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.2.1) by fun_prop))) ⟨hs, ht⟩)
    (fun _ h => ⟨h.1.le, h.2.le⟩)⟩

private noncomputable def gluedField (lam : D) :
    C(ActualCompatibleWindows (Ω := Ω) D × ((ℝ × ℝ) × (ℝ × ℝ)), ℝ) :=
  ContinuousMap.liftCover (cover D) (localField D lam)
    (fun n m z hn hm => value_eq D z.1 lam n m z.2 hn hm) (cover_nhds D)

private noncomputable def glue (p : ActualCompatibleWindows (Ω := Ω) D) : ExtendedSpace Ω D :=
  ((p.1 0).1, fun lam => (gluedField D lam).curry p)

private theorem glue_restrict (p : ActualCompatibleWindows (Ω := Ω) D) (n : ℕ) :
    extendedFutureRestriction D (-(n : ℝ)) (glue D p) = p.1 n := by
  -- The zero-window base and the glued local fields recover each coordinate.
  apply Prod.ext
  · exact (base_eq D p n).symm
  · funext lam
    ext q
    exact ContinuousMap.liftCover_coe (S := cover D) (φ := localField D lam)
      (hφ := fun n m z hn hm => value_eq D z.1 lam n m z.2 hn hm)
      (hS := cover_nhds D) (⟨(p, ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2))), q.1.1.2, q.2.1.2⟩ : cover D n)

omit [TopologicalSpace Ω] in
private theorem restriction_injective : Function.Injective (restriction (Ω := Ω) D) := by
  intro p q h
  -- Window zero determines the base; an early window detects each field value.
  have hc (n : ℕ) := congrArg (fun z : ActualCompatibleWindows (Ω := Ω) D => z.1 n) h
  apply Prod.ext
  · exact congrArg (fun z : FiniteStartLawSpace Ω D (-((0 : ℕ) : ℝ)) => z.1) (hc 0)
  · funext lam
    ext r
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-r.1.1) (-r.2.1))
    have hs : -(n : ℝ) ≤ r.1.1 := by linarith [le_max_left (-r.1.1) (-r.2.1)]
    have ht : -(n : ℝ) ≤ r.2.1 := by linarith [le_max_right (-r.1.1) (-r.2.1)]
    exact congrArg (fun z : FiniteStartLawSpace Ω D (-(n : ℝ)) =>
      z.2 lam ((⟨r.1.1, hs⟩, r.1.2), (⟨r.2.1, ht⟩, r.2.2))) (hc n)

/-- The actual-window analogue of `compatible_windows_homeomorph`. -/
theorem actual_compatible_windows_homeomorph :
    ∃ e : ExtendedSpace Ω D ≃ₜ ActualCompatibleWindows (Ω := Ω) D,
      ∀ p n, (e p).1 n = extendedFutureRestriction D (-(n : ℝ)) p := by
  -- Local evaluations glue jointly continuously, retaining the base of window zero.
  have hg : Continuous (glue (Ω := Ω) D) := by
    apply Continuous.prodMk
    · exact continuous_fst.comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact continuous_pi fun lam => (gluedField D lam).curry.continuous
  have hr (p : ActualCompatibleWindows (Ω := Ω) D) : restriction D (glue D p) = p := by
    apply Subtype.ext
    funext n
    exact glue_restrict D p n
  have hl (p : ExtendedSpace Ω D) : glue D (restriction D p) = p :=
    restriction_injective D (hr (restriction D p))
  have hc : Continuous (restriction (Ω := Ω) D) :=
    Continuous.subtype_mk (continuous_pi fun n => future_continuous D _) _
  refine ⟨{
    toFun := restriction D
    invFun := glue D
    left_inv := hl
    right_inv := hr
    continuous_toFun := hc
    continuous_invFun := hg
  }, ?_⟩
  intro p n
  rfl

section Probability

variable [MeasurableSpace Ω] [BorelSpace Ω] [PolishSpace Ω] [Countable D]

private abbrev Window (Ω : Type*) (D : Set ℝ) (S : ℝ) := FiniteStartLawSpace Ω D S

local instance (S : ℝ) : PolishSpace (FiniteStartLawSpace Ω D S) := by constructor
local instance : PolishSpace (ExtendedSpace Ω D) := by constructor

private def windowRestriction {T R : ℝ} (h : T ≤ R) : Window Ω D T → Window Ω D R :=
  finiteStartLawRestriction D T R h

omit [MeasurableSpace Ω] [BorelSpace Ω] [PolishSpace Ω] [Countable D] in
private theorem windowRestriction_continuous (T R : ℝ) (h : T ≤ R) :
    Continuous (windowRestriction (Ω := Ω) D h) := restriction_continuous D T R h

private def windowCoordinates (F : Finset ℕ) :
    Window Ω D (-((F.sup id : ℕ) : ℝ)) → ∀ i : F, Window Ω D (-((i : ℕ) : ℝ)) :=
  fun p i => windowRestriction D (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) i.2))) p

omit [PolishSpace Ω] in
private theorem windowCoordinates_measurable (F : Finset ℕ) :
    Measurable (windowCoordinates (Ω := Ω) D F) :=
  Measurable.of_eval fun _ => (windowRestriction_continuous D _ _ _).measurable

/-- `exists_unique_future_window_law`: consistent actual future-window probabilities have a unique global
probability law, by countable projective extension and compatible-window gluing. -/
theorem exists_unique_extended_future_window_law
    (L : ∀ S : ℝ, Measure (FiniteStartLawSpace Ω D S))
    (hprob : ∀ S, IsProbabilityMeasure (L S))
    (hcons : ∀ S T : ℝ, ∀ h : S ≤ T, Measure.map (finiteStartLawRestriction D S T h) (L S) = L T) :
    ∃! Q : Measure (ExtendedSpace Ω D), IsProbabilityMeasure Q ∧
      ∀ S : ℝ, Measure.map (extendedFutureRestriction D S) Q = L S := by
  classical
  let : ∀ n : ℕ, BorelSpace (Window Ω D (-(n : ℝ))) := fun _ => inferInstance
  let : ∀ n : ℕ, SecondCountableTopology (Window Ω D (-(n : ℝ))) := fun _ => inferInstance
  let : BorelSpace (∀ n : ℕ, Window Ω D (-(n : ℝ))) := Pi.borelSpace
  let (S : ℝ) : IsProbabilityMeasure (L S) := hprob S
  let P : ∀ F : Finset ℕ, Measure (∀ i : F, Window Ω D (-((i : ℕ) : ℝ))) :=
    fun F => Measure.map (windowCoordinates D F) (L (-((F.sup id : ℕ) : ℝ)))
  have hPprob (F : Finset ℕ) : IsProbabilityMeasure (P F) :=
    by dsimp [P]; infer_instance
  let (F : Finset ℕ) : IsProbabilityMeasure (P F) := hPprob F
  -- Finite collections are obtained by restriction from their largest window.
  have hP : IsProjectiveMeasureFamily (α := fun n : ℕ => Window Ω D (-(n : ℝ))) P := by
    intro I J hJI
    have hsup : J.sup id ≤ I.sup id := Finset.sup_mono hJI
    have hle : -((I.sup id : ℕ) : ℝ) ≤ -((J.sup id : ℕ) : ℝ) := neg_le_neg (Nat.cast_le.mpr hsup)
    change Measure.map (windowCoordinates D J) (L _) =
      Measure.map (Finset.restrict₂ (π := fun n : ℕ => Window Ω D (-(n : ℝ))) hJI) (Measure.map (windowCoordinates D I) (L _))
    rw [← hcons _ _ hle]
    change Measure.map (windowCoordinates D J) (Measure.map (windowRestriction D hle) (L _)) = _
    rw [Measure.map_map (windowCoordinates_measurable D J)
      (windowRestriction_continuous D _ _ hle).measurable,
      Measure.map_map (show Measurable (Finset.restrict₂
        (π := fun n : ℕ => Window Ω D (-(n : ℝ))) hJI) from
          .of_eval fun _ => measurable_pi_apply _) (windowCoordinates_measurable D I)]
    rfl
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ℕ (fun n => Window Ω D (-(n : ℝ))) P hP
  let : IsProbabilityMeasure μ := hμprob
  -- Adjacent compatibility holds on one countable intersection of full sets.
  have hcompat : ∀ᵐ p ∂μ, ∀ n, windowRestriction D
      (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
      (p (n + 1)) = p n := by
    apply ae_all_iff.mpr
    intro n
    let F : Finset ℕ := {n, n + 1}
    let : ∀ i : F, BorelSpace (Window Ω D (-((i : ℕ) : ℝ))) := fun _ => inferInstance
    let : ∀ i : F, SecondCountableTopology (Window Ω D (-((i : ℕ) : ℝ))) := fun _ => inferInstance
    let : BorelSpace (∀ i : F, Window Ω D (-((i : ℕ) : ℝ))) := Pi.borelSpace
    have hn : n ∈ F := by simp only [F, Finset.mem_insert, Finset.mem_singleton, true_or]
    have hn' : n + 1 ∈ F := by simp only [F, Finset.mem_insert, Finset.mem_singleton, or_true]
    let E : Set (∀ i : F, Window Ω D (-((i : ℕ) : ℝ))) :=
      {p | windowRestriction D (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
        (p ⟨n + 1, hn'⟩) = p ⟨n, hn⟩}
    have hE : MeasurableSet E :=
      (isClosed_eq
        ((windowRestriction_continuous D (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)) _).comp
          (continuous_apply (⟨n + 1, hn'⟩ : F)))
        (continuous_apply (⟨n, hn⟩ : F))).measurableSet
    have hfull : ∀ᵐ p ∂P F, p ∈ E := by
      apply (ae_map_iff (windowCoordinates_measurable D F).aemeasurable hE).mpr
      exact ae_of_all _ fun p => rfl
    rw [← hμ F] at hfull
    exact (ae_map_iff (by fun_prop) hE).mp hfull
  -- Concentration on compatible families permits transfer through the homeomorphism.
  obtain ⟨e, he⟩ := actual_compatible_windows_homeomorph (Ω := Ω) D
  let C : Set (∀ n : ℕ, Window Ω D (-(n : ℝ))) :=
    {p | ∀ n, windowRestriction D
      (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
      (p (n + 1)) = p n}
  have hC : MeasurableSet C := (compatible_closed (Ω := Ω) D).measurableSet
  let ν : Measure (ActualCompatibleWindows (Ω := Ω) D) := Measure.comap Subtype.val μ
  have hν : Measure.map (Subtype.val : ActualCompatibleWindows (Ω := Ω) D → _) ν = μ := by
    exact ((MeasurableEmbedding.subtype_coe hC).map_comap μ).trans
      (Measure.restrict_eq_self_of_ae_mem (by
        filter_upwards [hcompat] with p hp
        exact ⟨⟨p, hp⟩, rfl⟩))
  have hνprob : IsProbabilityMeasure ν :=
    (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap (by
      filter_upwards [hcompat] with p hp
      exact ⟨⟨p, hp⟩, rfl⟩)
  let : IsProbabilityMeasure ν := hνprob
  let Q := Measure.map e.symm ν
  have hQprob : IsProbabilityMeasure Q :=
    by dsimp [Q]; infer_instance
  let R : (ExtendedSpace Ω D) → ∀ n : ℕ, Window Ω D (-(n : ℝ)) :=
    fun p n => extendedFutureRestriction D (-(n : ℝ)) p
  have hR : Measurable R := Measurable.of_eval fun n =>
    (future_continuous D _).measurable
  have hRQ : Measure.map R Q = μ := by
    rw [Measure.map_map hR e.symm.measurable]
    have heq : R ∘ e.symm = (Subtype.val : ActualCompatibleWindows (Ω := Ω) D → _) := by
      funext p n
      change extendedFutureRestriction D (-(n : ℝ)) (e.symm p) = p.1 n
      rw [← he (e.symm p) n, e.apply_symm_apply]
    rw [heq, hν]
  -- The finite projective marginals determine the global law uniquely.
  have hlim (Q' : Measure (ExtendedSpace Ω D))
      (hQ' : ∀ S, Measure.map (extendedFutureRestriction D S) Q' = L S) :
      IsProjectiveLimit (α := fun n : ℕ => Window Ω D (-(n : ℝ))) (Measure.map R Q') P := by
    intro F
    rw [Measure.map_map (by fun_prop) hR]
    change Measure.map (F.restrict ∘ R) Q' = P F
    rw [show F.restrict ∘ R = windowCoordinates D F ∘ extendedFutureRestriction D (-((F.sup id : ℕ) : ℝ)) by rfl,
      ← Measure.map_map (windowCoordinates_measurable D F)
        (future_continuous D _).measurable, hQ']
  -- The singleton projective marginals recover each exhaustion window.
  have hQwindow (n : ℕ) : Measure.map (extendedFutureRestriction D (-(n : ℝ))) Q = L (-(n : ℝ)) := by
    have hm := hμ ({n} : Finset ℕ)
    have heval : Measurable (fun p : ∀ i : ({n} : Finset ℕ), Window Ω D (-((i : ℕ) : ℝ)) =>
        p ⟨n, by simp⟩) := measurable_pi_apply _
    have hm' := congrArg (Measure.map (fun p : ∀ i : ({n} : Finset ℕ),
      Window Ω D (-((i : ℕ) : ℝ)) => p ⟨n, by simp⟩)) hm
    rw [Measure.map_map heval (by fun_prop)] at hm'
    change Measure.map (fun p => p n) μ = _ at hm'
    rw [← hRQ, Measure.map_map (measurable_pi_apply n) hR] at hm'
    change Measure.map (extendedFutureRestriction D (-(n : ℝ))) Q = _ at hm'
    rw [hm']
    change Measure.map _ (Measure.map (windowCoordinates D {n}) (L _)) = _
    rw [Measure.map_map heval (windowCoordinates_measurable D _)]
    exact hcons _ _ (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) (by simp : n ∈ ({n} : Finset ℕ)))))
  -- Any real cutoff is a restriction of a sufficiently early integer window.
  have hQall (S : ℝ) : Measure.map (extendedFutureRestriction D S) Q = L S := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-S)
    have hle : -(n : ℝ) ≤ S := by linarith
    rw [← hcons _ _ hle, ← hQwindow n]
    change _ = Measure.map (windowRestriction D hle) (Measure.map (extendedFutureRestriction D (-(n : ℝ))) Q)
    rw [Measure.map_map (windowRestriction_continuous D _ _ _).measurable
        (future_continuous D _).measurable]
    rfl
  -- Injectivity of the restriction map transfers projective uniqueness.
  refine ⟨Q, ⟨hQprob, hQall⟩, ?_⟩
  intro Q' hQ'
  have hmap : Measure.map R Q' = Measure.map R Q :=
    (hlim Q' hQ'.2).unique (hlim Q hQall)
  exact ((continuous_pi fun n => future_continuous D _).measurableEmbedding
    (show Function.Injective R from fun p q h =>
      restriction_injective D (Subtype.ext h))).map_injective hmap


end Probability

end KPZErgodicity

end
