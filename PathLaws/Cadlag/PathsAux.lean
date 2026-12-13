module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PathLaws.Measure.FiniteEvaluationExt
public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import PathLaws.Frozen.KH.Cadlag.Eval
public import PathLaws.Frozen.KH.Cadlag.DenseRestriction
public import PathLaws.Frozen.KH.Cadlag.RationalFiniteEval
public import PathLaws.Frozen.KH.Cadlag.ProfileProjection
public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import PathLaws.Frozen.KH.Cadlag.MonotoneRationalProfiles
public import PathLaws.Frozen.KH.Cadlag.RationalAbove
public import PathLaws.Frozen.KH.Cadlag.RationalBelow

@[expose] public section

/-!
# Coordinate-measurable càdlàg paths and monotone profile limits

General mathematics for H, arXiv:2309.17276v3, `sec:KPZH_cons_sec`,
`prop:KPZH_cons`, `eqn:KPZHdef`, `eqn:KHbig_mont`, and `thm:dist_invar`.
Errata applied: KH-E22 (locally uniform limits and rational agreement),
KH-E55 (the spatially continuous pointwise limits give càdlàg profile paths).
Providers for the panel-approved path-space statements.
The deterministic rational extension is proved in `PathLaws.Cadlag.Paths`.

`CadlagPath C(ℝ, ℝ)` is the source's `D(ℝ,C(ℝ))`. Its measurable structure
is the coordinate σ-field, with the Borel structure on each profile space.
The topology on `C(ℝ, ℝ)` is compact-open, hence convergence there means
locally uniform spatial convergence. No Skorokhod metric is introduced.

Consumption: `prop:KPZH_cons` uses the measurable rational extension and
law uniqueness; `eqn:KPZHdef` uses the simultaneous deterministic limits.
The rational product law is supplied by the existing
`existsUnique_projective_limit_probability_measure_provider`, not reconstructed here.
`thm:dist_invar` (i–iii) uses coordinate measurability and law uniqueness
after the finite-law identities and deterministic path transformations.
Rational agreement needs the equality-of-laws step; it does not follow
from monotonicity alone. There are no unresolved statement choices here.
-/

namespace PathLaws.Cadlag

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

universe u

example (E : Type u) [TopologicalSpace E] :
    CadlagPath E = {f : ℝ → E // IsCadlag f} := rfl

example (E : Type u) [TopologicalSpace E] [MeasurableSpace E] :
    (inferInstance : MeasurableSpace (CadlagPath E)) =
      MeasurableSpace.comap (fun F : CadlagPath E => F.1) MeasurableSpace.pi := rfl

example {E : Type u} [TopologicalSpace E] (t : ℝ) (F : CadlagPath E) :
    eval t F = F.1 t := rfl

example {E : Type u} [TopologicalSpace E] (D : Set ℝ) (F : CadlagPath E) :
    denseRestriction D F = fun t : D => F.1 t.1 := rfl

example {E : Type u} [TopologicalSpace E] (A : Finset ℚ) (F : CadlagPath E) :
    rationalFiniteEval A F = fun q : A => F.1 (q.1 : ℝ) := rfl

example {ι : Type*} (t : ι → ℝ) (F : CadlagPath C(ℝ, ℝ)) (x : ℝ) (i : ι) :
    profileProjection t F x i = F.1 (t i) x := rfl

example (f g : C(ℝ, ℝ)) :
    increment_le f g ↔ ∀ x y : ℝ, x ≤ y → f y - f x ≤ g y - g x := Iff.rfl

example {ι : Type*} (f : ι → C(ℝ, ℝ)) :
    pinned_profiles f ↔ ∀ i, f i 0 = 0 := Iff.rfl

example {ι : Type*} [Preorder ι] (f : ι → C(ℝ, ℝ)) :
    monotone_increments f ↔ ∀ i j, i ≤ j →
      ∀ x y : ℝ, x ≤ y → f i y - f i x ≤ f j y - f j x := Iff.rfl

example : MonotoneRationalProfiles =
    {f : ℚ → C(ℝ, ℝ) // (∀ q, f q 0 = 0) ∧
      ∀ p q, p ≤ q → ∀ x y : ℝ, x ≤ y → f p y - f p x ≤ f q y - f q x} := rfl

example (l : ℝ) : rationalAbove l =
    Filter.comap ((↑) : ℚ → ℝ) (𝓝[>] l) := rfl

example (l : ℝ) : rationalBelow l =
    Filter.comap ((↑) : ℚ → ℝ) (𝓝[<] l) := rfl

/-- Coordinate evaluations are measurable in H's `sec:KPZH_cons_sec` σ-field. -/
theorem measurable_eval_provider {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    (t : ℝ) : Measurable (eval (E := E) t) := by
  exact (measurable_pi_apply t).comp (comap_measurable (fun F : CadlagPath E => F.1))

/-- Coordinate measurability characterizes maps into the path space of
H `sec:KPZH_cons_sec`; useful for the pushforward and invariance maps. -/
theorem measurable_iff_eval_provider {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] (X : Ω → CadlagPath E) :
    Measurable X ↔ ∀ t : ℝ, Measurable (fun ω => eval t (X ω)) := by
  constructor
  · intro h t
    exact (measurable_eval_provider t).comp h
  · intro h
    exact measurable_comap_iff.mpr (Measurable.of_eval h)

/-- The finite vector-path projections defining the σ-field in
H `sec:KPZH_cons_sec` are measurable. -/
theorem measurable_profileProjection_provider {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    Measurable (profileProjection t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval x).comp (measurable_eval_provider (t i))

/-- The compact-window gap estimate used in H `eqn:KPZHdef`. -/
-- ERRATUM KH-E22: pinning bounds the spatial gap by the full-window increment gap.
theorem dist_le_increment_gap_provider (f g : C(ℝ, ℝ))
    (hf : f 0 = 0) (hg : g 0 = 0) (hfg : increment_le f g)
    (A B x : ℝ) (hA : A ≤ 0) (hB : 0 ≤ B) (hx : x ∈ Icc A B) :
    dist (f x) (g x) ≤ (g B - g A) - (f B - f A) := by
  -- Increment order makes the difference profile increasing.
  have hAx := hfg A x hx.1
  have hxB := hfg x B hx.2
  have hA0 := hfg A 0 hA
  have h0B := hfg 0 B hB
  rw [hf, hg] at hA0 h0B
  -- Pinning places zero between the two endpoint differences.
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith


/-- The coordinate σ-field is exactly the σ-field generated by the finite
vector-path projections in H `sec:KPZH_cons_sec`. -/
theorem measurableSpace_eq_iSup_profileProjection_provider :
    (inferInstance : MeasurableSpace (CadlagPath C(ℝ, ℝ))) =
      ⨆ A : Finset ℝ, MeasurableSpace.comap
        (profileProjection (fun t : A => t.1))
        (inferInstance : MeasurableSpace C(ℝ, A → ℝ)) := by
  -- Each finite projection is measurable for the coordinate sigma-field.
  apply le_antisymm ?_ (iSup_le fun A =>
    (measurable_profileProjection_provider (fun t : A => t.1)).comap_le)
  let m : MeasurableSpace (CadlagPath C(ℝ, ℝ)) :=
    ⨆ A : Finset ℝ, MeasurableSpace.comap
      (profileProjection (fun t : A => t.1))
      (inferInstance : MeasurableSpace C(ℝ, A → ℝ))
  change coordinateMeasurableSpace _ ≤ m
  -- Singleton projections recover each profile coordinate.
  have hm (t : ℝ) : @Measurable _ _ m _ (eval t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have hp : @Measurable _ _ m _
        (profileProjection (fun s : ({t} : Finset ℝ) => s.1)) :=
      measurable_iff_comap_le.mpr (by exact le_iSup (fun A : Finset ℝ =>
        MeasurableSpace.comap (profileProjection (fun s : A => s.1))
          (inferInstance : MeasurableSpace C(ℝ, A → ℝ))) ({t} : Finset ℝ))
    exact (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ))).comp
      ((ContinuousMap.measurable_eval x).comp hp)
  change MeasurableSpace.comap (fun F : CadlagPath C(ℝ, ℝ) => F.1) MeasurableSpace.pi ≤ m
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  exact iSup_le fun t => (hm t).comap_le

/-- Right continuity makes any dense parameter set generate all coordinates;
this is the uniqueness mechanism in H `prop:KPZH_cons`. -/
theorem measurableSpace_eq_comap_denseRestriction_provider
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (D : Set ℝ) (hD : Dense D) :
    (inferInstance : MeasurableSpace (CadlagPath E)) =
      MeasurableSpace.comap (denseRestriction (E := E) D) MeasurableSpace.pi := by
  let e := denseRestriction (E := E) D
  have he : Measurable e := Measurable.of_eval fun t => measurable_eval_provider t.1
  apply le_antisymm ?_ he.comap_le
  -- Approach each parameter from above through the dense set.
  have hm (t : ℝ) :
      @Measurable _ _ (MeasurableSpace.comap e MeasurableSpace.pi) _ (eval t) := by
    let : MeasurableSpace (CadlagPath E) := MeasurableSpace.comap e MeasurableSpace.pi
    obtain ⟨u, _, hu, ht⟩ := hD.exists_seq_strictAnti_tendsto t
    apply measurable_of_tendsto_metrizable (f := fun n (F : CadlagPath E) => F.1 (u n))
    · intro n
      exact (measurable_pi_apply (⟨u n, (hu n).2⟩ : D)).comp (comap_measurable e)
    · apply tendsto_pi_nhds.mpr
      intro F
      exact (F.2.isRightContinuous t).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall fun n => (hu n).1⟩)
  change MeasurableSpace.comap (fun F : CadlagPath E => F.1) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  exact iSup_le fun t => (hm t).comap_le

/-- Dense finite-dimensional laws determine a finite càdlàg law, as needed
for uniqueness in H `prop:KPZH_cons`. The empty finite set records mass. -/
theorem eq_of_finset_eval_map_eq_on_dense_provider
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (CadlagPath E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Set ℝ) (hD : Dense D)
    (h : ∀ A : Finset D,
      μ.map (fun F (t : A) => F.1 t.1.1) =
        ν.map (fun F (t : A) => F.1 t.1.1)) : μ = ν := by
  let e := denseRestriction (E := E) D
  have he : Measurable e := Measurable.of_eval fun t => measurable_eval_provider t.1
  -- Projective uniqueness includes the empty marginal, hence the total mass.
  let P : (A : Finset D) → Measure (A → E) :=
    fun A => μ.map (fun F (t : A) => F.1 t.1.1)
  have hμ : IsProjectiveLimit (μ.map e) P := by
    intro A
    rw [Measure.map_map (Finset.measurable_restrict A) he]
    rfl
  have hν : IsProjectiveLimit (ν.map e) P := by
    intro A
    rw [Measure.map_map (Finset.measurable_restrict A) he]
    exact (h A).symm
  have hmap := hμ.unique hν
  -- Recover measures through the sigma-field generated by the dense coordinates.
  apply Measure.ext
  intro S hS
  have hSc : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] S :=
    measurableSpace_eq_comap_denseRestriction_provider (E := E) D hD ▸ hS
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hSc
  rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hmap]


/-- Outer continuous profiles give a common local spatial modulus for all
intermediate drifts in H `eqn:KHbig_mont`. -/
-- ERRATUM KH-E22: derive the common modulus from increment order.
theorem exists_common_local_modulus_provider (f : ℚ → C(ℝ, ℝ))
    (hmono : monotone_increments f) (a b : ℚ) (hab : a ≤ b)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, a ≤ q → q ≤ b →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (f q x) (f q y) < ε := by
  -- A degenerate drift window consists of a single continuous profile.
  rcases hab.eq_or_lt with rfl | _
  · obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (f a).continuous.continuousOn) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q haq hqa x hx y hy hxy
    have hq : q = a := le_antisymm hqa haq
    subst q
    exact hmod x hx y hy hxy
  -- The two outer continuous profiles are uniformly continuous on the compact window.
  have ha := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous (f a).continuous.continuousOn)
  have hb := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous (f b).continuous.continuousOn)
  obtain ⟨δa, hδa, hfa⟩ := ha ε hε
  obtain ⟨δb, hδb, hfb⟩ := hb ε hε
  refine ⟨min δa δb, lt_min hδa hδb, ?_⟩
  intro q haq hqb x hx y hy hxy
  have hax := hfa x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have hbx := hfb x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
  -- Every intermediate increment lies between the outer increments.
  rw [Real.dist_eq, abs_lt] at hax hbx ⊢
  rcases le_total x y with hle | hle
  · have hlow := hmono a q haq x y hle
    have hupp := hmono q b hqb x y hle
    constructor <;> linarith
  · have hlow := hmono a q haq y x hle
    have hupp := hmono q b hqb y x hle
    constructor <;> linarith


/-- Rational finite-dimensional laws determine the càdlàg law in
H `prop:KPZH_cons` and the law identities in `thm:dist_invar` (i–iii). -/
theorem eq_of_rationalFiniteEval_map_eq_provider
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (CadlagPath E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Finset ℚ,
      μ.map (rationalFiniteEval A) = ν.map (rationalFiniteEval A)) : μ = ν := by
  classical
  -- Apply dense-coordinate uniqueness to the range of the rational embedding.
  apply eq_of_finset_eval_map_eq_on_dense_provider μ ν
    (range ((↑) : ℚ → ℝ)) Rat.denseRange_cast
  intro A
  let e : ℚ ≃ range ((↑) : ℚ → ℝ) := Equiv.ofInjective _ Rat.cast_injective
  let B : Finset ℚ := A.image e.symm
  let r (t : A) : B := ⟨e.symm t.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩
  -- Reindex each finite marginal, including the empty marginal that records mass.
  let v : (B → E) → (A → E) := fun z t => z (r t)
  have hv : Measurable v := Measurable.of_eval fun t => measurable_pi_apply (r t)
  have heval : Measurable (rationalFiniteEval (E := E) B) :=
    Measurable.of_eval fun q => measurable_eval_provider (q.1 : ℝ)
  have hcoord (t : A) : ((r t).1 : ℝ) = t.1.1 :=
    congrArg Subtype.val (e.apply_symm_apply t.1)
  have hcomp : v ∘ rationalFiniteEval (E := E) B =
      fun F (t : A) => F.1 t.1.1 := by
    funext F t
    exact congrArg F.1 (hcoord t)
  have hmap := congrArg (Measure.map v) (h B)
  rw [Measure.map_map hv heval, Measure.map_map hv heval, hcomp] at hmap
  exact hmap


/-- The rational order and pinning set in H `mubetamont` is measurable. -/
theorem measurableSet_pinned_monotone_profiles_provider :
    MeasurableSet {f : ℚ → C(ℝ, ℝ) | pinned_profiles f ∧ monotone_increments f} := by
  -- Pinning and each increment inequality are closed conditions in the product topology.
  have hp : IsClosed {f : ℚ → C(ℝ, ℝ) | pinned_profiles f} := by
    change IsClosed {f : ℚ → C(ℝ, ℝ) | ∀ q, f q 0 = 0}
    simp only [ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq
      ((continuous_eval_const 0).comp (continuous_apply q)) continuous_const
  have hm : IsClosed {f : ℚ → C(ℝ, ℝ) | monotone_increments f} := by
    change IsClosed {f : ℚ → C(ℝ, ℝ) | ∀ p q, p ≤ q →
      ∀ x y : ℝ, x ≤ y → f p y - f p x ≤ f q y - f q x}
    simp only [ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_le
      (((continuous_eval_const y).comp (continuous_apply p)).sub
        ((continuous_eval_const x).comp (continuous_apply p)))
      (((continuous_eval_const y).comp (continuous_apply q)).sub
        ((continuous_eval_const x).comp (continuous_apply q)))
  exact (hp.inter hm).measurableSet


/-- Rational parameter and spatial finite evaluations suffice for the law
in H `prop:KPZH_cons`. The spatial-law step reuses
`PathLaws.eq_of_finset_eval_map_eq_on_dense`. -/
theorem eq_of_rational_spatial_eval_map_eq_provider
    (μ ν : Measure (CadlagPath C(ℝ, ℝ))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (A B : Finset ℚ),
      μ.map (fun F (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ)) =
        ν.map (fun F (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ))) : μ = ν := by
  classical
  apply eq_of_rationalFiniteEval_map_eq_provider
  intro A
  let p := profileProjection (fun q : A => (q.1 : ℝ))
  have hp : Measurable p := measurable_profileProjection_provider _
  -- Identify the continuous vector-path law by the existing dense spatial theorem.
  have hvec : μ.map p = ν.map p := by
    apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _
      (range ((↑) : ℚ → ℝ)) Rat.denseRange_cast
    intro S
    let e : ℚ ≃ range ((↑) : ℚ → ℝ) := Equiv.ofInjective _ Rat.cast_injective
    let B : Finset ℚ := S.image e.symm
    let r (x : S) : B := ⟨e.symm x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
    let v : (A → B → ℝ) → (S → A → ℝ) := fun z x q => z q (r x)
    have hv : Measurable v := Measurable.of_eval fun x => Measurable.of_eval fun q =>
      (measurable_pi_apply (r x)).comp (measurable_pi_apply q)
    have hμ : Measurable (fun F : CadlagPath C(ℝ, ℝ) =>
        fun (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ)) :=
      Measurable.of_eval fun q => Measurable.of_eval fun x =>
        (ContinuousMap.measurable_eval (x.1 : ℝ)).comp (measurable_eval_provider (q.1 : ℝ))
    have heval : Measurable (fun g : C(ℝ, A → ℝ) => fun x : S => g x.1.1) :=
      Measurable.of_eval fun x => ContinuousMap.measurable_eval x.1.1
    have hcoord (x : S) : ((r x).1 : ℝ) = x.1.1 := by
      exact congrArg Subtype.val (e.apply_symm_apply x.1)
    have hcomp : (fun g : C(ℝ, A → ℝ) => fun x : S => g x.1.1) ∘ p =
        v ∘ (fun F : CadlagPath C(ℝ, ℝ) =>
          fun (q : A) (x : B) => F.1 (q.1 : ℝ) (x.1 : ℝ)) := by
      funext F x q
      exact congrArg (F.1 (q.1 : ℝ)) (hcoord x).symm
    rw [Measure.map_map heval hp, Measure.map_map heval hp, hcomp,
      ← Measure.map_map hv hμ, ← Measure.map_map hv hμ, h A B]
  -- Recover the tuple of scalar profiles from the continuous vector path.
  let r : C(ℝ, A → ℝ) → (A → C(ℝ, ℝ)) :=
    fun g q => ⟨fun x => g x q, (continuous_apply q).comp g.continuous⟩
  have hr : Measurable r := Measurable.of_eval fun q =>
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      (measurable_pi_apply q).comp (ContinuousMap.measurable_eval x)
  have hcomp : r ∘ p = rationalFiniteEval A := by
    funext F q
    apply ContinuousMap.ext
    intro x
    rfl
  have hm := congrArg (Measure.map r) hvec
  rw [Measure.map_map hr hp, Measure.map_map hr hp, hcomp] at hm
  exact hm


/-- Monotone compact convergence for pinned increment-ordered profiles,
as used on the two spatial half-lines in H `cor:SHEBuse=KPZH`. -/
theorem tendsto_atTop_of_monotone_increments {ι : Type*} [Preorder ι]
    (f : ι → C(ℝ, ℝ)) (g : C(ℝ, ℝ)) (hpin : pinned_profiles f)
    (hmono : monotone_increments f)
    (hlim : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  -- On the positive half-line the values increase with the drift.
  have hpos : TendstoUniformlyOn (fun i x => f i x) g atTop (K ∩ Ici 0) := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto (hK.inter_right isClosed_Ici)
      (fun i => (f i).continuous.continuousOn) _ g.continuous.continuousOn
      (fun x _ => hlim x)
    intro x hx i j hij
    have h := hmono i j hij 0 x hx.2
    rw [hpin i, hpin j] at h
    linarith only [h]
  -- On the negative half-line the values decrease with the drift.
  have hneg : TendstoUniformlyOn (fun i x => f i x) g atTop (K ∩ Iic 0) := by
    apply Antitone.tendstoUniformlyOn_of_forall_tendsto (hK.inter_right isClosed_Iic)
      (fun i => (f i).continuous.continuousOn) _ g.continuous.continuousOn
      (fun x _ => hlim x)
    intro x hx i j hij
    have h := hmono i j hij x 0 hx.2
    rw [hpin i, hpin j] at h
    linarith only [h]
  -- Combine the two uniform estimates on the compact window.
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpos ε hε,
    Metric.tendstoUniformlyOn_iff.mp hneg ε hε] with i hi hj x hx
  rcases le_total 0 x with h | h
  · exact hi x ⟨hx, h⟩
  · exact hj x ⟨hx, h⟩

/-- The generic càdlàg upgrade used in H `cor:SHEBuse=KPZH`: continuous
spatial one-sided limits and parameter monotonicity give locally uniform
one-sided convergence. The right pointwise limit is the current profile. -/
-- ERRATUM KH-E55: apply monotone compact convergence on each side of the spatial origin.
theorem isCadlag_of_pointwise_one_sided_limits_provider
    (f L : ℝ → C(ℝ, ℝ)) (hpin : pinned_profiles f)
    (hmono : monotone_increments f)
    (hright : ∀ l x : ℝ,
      Tendsto (fun α : ℝ => f α x) (𝓝[>] l) (𝓝 (f l x)))
    (hleft : ∀ l x : ℝ,
      Tendsto (fun α : ℝ => f α x) (𝓝[<] l) (𝓝 (L l x))) :
    IsCadlag f ∧ ∀ l : ℝ, Tendsto f (𝓝[<] l) (𝓝 (L l)) := by
  -- Increasing parameters below l give the left profile by compact convergence.
  have hl (l : ℝ) : Tendsto f (𝓝[<] l) (𝓝 (L l)) := by
    apply (tendsto_comp_coe_Iio_atTop (a := l)).mp
    apply tendsto_atTop_of_monotone_increments (fun i : Iio l => f i) (L l)
      (fun i => hpin i) (fun i j hij => hmono i j hij)
    intro x
    exact (tendsto_comp_coe_Iio_atTop (a := l)).mpr (hleft l x)
  -- For decreasing parameters above l, negate the profiles to restore increment order.
  have hr (l : ℝ) : Tendsto f (𝓝[>] l) (𝓝 (f l)) := by
    apply (tendsto_comp_coe_Ioi_atBot (a := l)).mp
    let g : (Ioi l)ᵒᵈ → C(ℝ, ℝ) := fun i => -f i.1
    have hg : Tendsto g (atTop : Filter (Ioi l)ᵒᵈ) (𝓝 (-f l)) := by
      apply tendsto_atTop_of_monotone_increments (ι := (Ioi l)ᵒᵈ) g (-f l)
      · intro i
        change -(f i.1 0) = 0
        rw [hpin i.1, neg_zero]
      · intro i j hij x y hxy
        have h := hmono j.1 i.1 hij x y hxy
        change -f i.1 y - -f i.1 x ≤ -f j.1 y - -f j.1 x
        linarith only [h]
      · intro x
        exact ((tendsto_comp_coe_Ioi_atBot (a := l)).mpr (hright l x)).neg
    have hg' : Tendsto (fun i : Ioi l => -f i.1) atBot (𝓝 (-f l)) := by
      convert! hg using 1
    have hn := hg'.neg
    simpa only [neg_neg] using hn
  exact ⟨⟨hr, fun l => ⟨L l, hl l⟩⟩, hl⟩


/-- Ordered real variables of equal law agree almost surely, the scalar
identification step in H `prop:KPZH_cons`. -/
theorem ae_eq_of_le_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {u v : Ω → ℝ}
    (h : ProbabilityTheory.IdentDistrib u v μ μ) (hle : u ≤ᵐ[μ] v) : u =ᵐ[μ] v := by
  -- A bounded strictly increasing test avoids any moment assumption.
  have hb (w : Ω → ℝ) (hw : AEMeasurable w μ) :
      Integrable (fun ω => Real.arctan (w ω)) μ := by
    apply Integrable.of_bound (Real.continuous_arctan.measurable.comp_aemeasurable hw).aestronglyMeasurable
      (Real.pi / 2)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have heq := (integral_eq_iff_of_ae_le (hb u h.aemeasurable_fst)
    (hb v h.aemeasurable_snd) (hle.mono fun _ hω => Real.arctan_mono hω)).mp
      (h.comp Real.continuous_arctan.measurable).integral_eq
  exact heq.mono fun _ hω => Real.arctan_injective hω

/-- Ordered pinned profiles with identical laws agree almost surely. In
H `prop:KPZH_cons` this identifies both rational limits with the original
rational coordinate after their Brownian marginal laws are established. -/
-- ERRATUM KH-E22: rational agreement uses equal laws in addition to order.
theorem ae_eq_of_increment_le_of_map_eq_provider {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → C(ℝ, ℝ))
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hpin : ∀ᵐ ω ∂μ, X ω 0 = 0 ∧ Y ω 0 = 0)
    (horder : ∀ᵐ ω ∂μ, increment_le (X ω) (Y ω))
    (hlaw : μ.map X = μ.map Y) : X =ᵐ[μ] Y := by
  have hid : ProbabilityTheory.IdentDistrib X Y μ μ := ⟨hX, hY, hlaw⟩
  -- At each rational spatial point pinning turns increment order into value order.
  have hq (q : ℚ) : (fun ω => X ω (q : ℝ)) =ᵐ[μ] (fun ω => Y ω (q : ℝ)) := by
    have hd := hid.comp (ContinuousMap.measurable_eval (q : ℝ))
    rcases le_total 0 (q : ℝ) with hq | hq
    · apply ae_eq_of_le_of_identDistrib μ hd
      filter_upwards [hpin, horder] with ω hp ho
      have hh := ho 0 (q : ℝ) hq
      rw [hp.1, hp.2] at hh
      change X ω (q : ℝ) ≤ Y ω (q : ℝ)
      linarith only [hh]
    · apply Filter.EventuallyEq.symm
      apply ae_eq_of_le_of_identDistrib μ hd.symm
      filter_upwards [hpin, horder] with ω hp ho
      have hh := ho (q : ℝ) 0 hq
      rw [hp.1, hp.2] at hh
      change Y ω (q : ℝ) ≤ X ω (q : ℝ)
      linarith only [hh]
  -- Countability gives one event, and spatial continuity extends agreement to all reals.
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  apply ContinuousMap.ext
  exact congrFun (Rat.denseRange_cast.equalizer (X ω).continuous (Y ω).continuous (funext hω))

end PathLaws.Cadlag

