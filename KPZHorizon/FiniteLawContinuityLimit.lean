module

public import KPZHorizon.FiniteLawContinuityLimitAux

@[expose] public section

/-! # Weak continuity of the finite KPZ horizon laws

H, Lemma 2.5, `lem:mubetaweak`.
Coupled finite evaluations converge first; Brownian coordinate tightness
and compact exhaustion then identify the whole-line limit.
KH-E19 restricts all sequence laws to the actual valid parameter indices.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues PathLaws.WholeLine

namespace KPZHorizon.FiniteLawContinuity

/-- H `lem:mubetaweak`: Brownian coordinate tightness and the coupled finite
evaluations give weak convergence for sequences of valid parameters. -/
theorem mu_tendsto_of_valid_parameters
    {k : ℕ} (β : PositiveTemperature) (βN : ℕ → PositiveTemperature)
    (lam : OrderedDrifts k) (lamN : ℕ → OrderedDrifts k)
    (hβ : Tendsto (fun N => (βN N).1) atTop (𝓝 β.1))
    (hlam : ∀ i, Tendsto (fun N => (lamN N).1 i) atTop (𝓝 (lam.1 i)))
    (μN : ℕ → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N, is_mu (βN N) (lamN N) (μN N)) (hμ : is_mu β lam μ) :
    Tendsto (fun N => (μN N).map
      (fun Y => bundleProfiles (fun i => (Y i).1))) atTop
      (𝓝 (μ.map (fun Y => bundleProfiles (fun i => (Y i).1)))) := by
  let V : (Fin k → PinnedPath) → C(ℝ, Fin k → ℝ) :=
    fun Y => bundleProfiles (fun i => (Y i).1)
  have cV : Continuous V := continuous_bundleProfiles_provider.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  let Q : ℕ → ProbabilityMeasure C(ℝ, Fin k → ℝ) := fun N => (μN N).map V
  let P : ProbabilityMeasure C(ℝ, Fin k → ℝ) := μ.map V
  -- First identify the finite-dimensional limits by the common-input coupling.
  have hfdd (A : Finset ℝ) :
      Tendsto (fun N => (Q N).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A))) := by
    -- Reuse the source's dominated-convergence argument for all finite evaluations.
    have hf := mu_finite_evaluation_tendsto β βN lam lamN hβ hlam μN μ hμN hμ A
    have me : Measurable (finiteSpatialEval (E := Fin k → ℝ) A) :=
      Measurable.of_eval fun x => ContinuousMap.measurable_eval x.1
    have he (M : ProbabilityMeasure (Fin k → PinnedPath)) :
        (M.map V).map (finiteSpatialEval A) =
          M.map (fun Y => fun x : A => fun i => Y i x.1) := by
      apply Subtype.ext
      change (M.toMeasure.map V).map (finiteSpatialEval A) =
        M.toMeasure.map (fun Y => fun x : A => fun i => Y i x.1)
      rw [Measure.map_map me cV.measurable]
      rfl
    simpa only [Q, P, he] using hf
  -- Each scalar output has the Brownian law at its own deterministic drift.
  have hcoord (N : ℕ) (i : Fin k) :=
    mu_coordinate_brownian (βN N) (lamN N) (μN N) (hμN N) i
  have hcoordP (i : Fin k) := mu_coordinate_brownian β lam μ hμ i
  have htight (i : Fin k) (m : ℕ) : IsTightMeasureSet
      (Set.range (fun N => ((Q N).map
        (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure)) := by
    let e : (Fin k → PinnedPath) → C(ℝ, ℝ) := fun Y => (Y i).1
    have ce : Continuous e := continuous_subtype_val.comp (continuous_apply i)
    let R : ℕ → ProbabilityMeasure C(ℝ, ℝ) := fun N => (μN N).map e
    let S : ProbabilityMeasure C(ℝ, ℝ) := μ.map e
    have hR (N : ℕ) : PathLaws.is_two_sided_brownian_with_drift id (R N) 1
        ((lamN N).1 i) :=
      (brownian_map_iff (μN N).toMeasure e ce.measurable id measurable_id 1
        ((lamN N).1 i)).mpr (hcoord N i)
    have hS : PathLaws.is_two_sided_brownian_with_drift id S 1 (lam.1 i) :=
      (brownian_map_iff μ.toMeasure e ce.measurable id measurable_id 1 (lam.1 i)).mpr (hcoordP i)
    -- Converging Brownian drifts make every compact-window marginal tight.
    have ht := tight_brownian_windows R S (lam.1 i) (fun N => (lamN N).1 i)
      (hlam i) hR hS m
    have cp : Continuous (profileCoordinate (ι := Fin k) i) :=
      ContinuousMap.continuous_postcomp (ContinuousMap.eval i)
    have cw : Continuous (fun f : C(ℝ, Fin k → ℝ) =>
        restrictToWindow m (profileCoordinate i f)) :=
      (continuous_restrictToWindow_provider m).comp cp
    have he (N : ℕ) : ((Q N).map
        (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure =
        ((R N).map (restrictToWindow m)).toMeasure := by
      change ((μN N).toMeasure.map V).map
        (fun f => restrictToWindow m (profileCoordinate i f)) =
        ((μN N).toMeasure.map e).map (restrictToWindow m)
      rw [Measure.map_map cw.measurable cV.measurable,
        Measure.map_map (continuous_restrictToWindow_provider m).measurable ce.measurable]
      rfl
    simpa only [he] using ht
  -- Compact exhaustion and finite-product tightness identify the whole-line limit.
  exact tendsto_vector_paths_of_tight_window_marginals_of_fdd_provider Q P htight hfdd

end KPZHorizon.FiniteLawContinuity

namespace KPZHorizon

/-- H Lemma 2.5, `lem:mubetaweak`: the finite horizon laws vary weakly
continuously with temperature and ordered drifts through the valid indices. -/
theorem mu_weak_continuity_provider
    {k : ℕ} (β : PositiveTemperature) (lam : OrderedDrifts k)
    (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i)))
    (μN : ValidParameterIndices βN lamN → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N : ValidParameterIndices βN lamN,
      is_mu ⟨βN N.1, N.2.1⟩ ⟨lamN N.1, N.2.2⟩ (μN N))
    (hμ : is_mu β lam μ) :
    (∀ᶠ N in atTop, 0 < βN N ∧ StrictMono (lamN N)) ∧
      Tendsto (fun N => (μN N).map
        (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)))
        (Filter.comap (Subtype.val : ValidParameterIndices βN lamN → ℕ) atTop)
        (𝓝 (μ.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)))) := by
  refine ⟨eventually_valid_parameters β lam βN lamN hβ hlam, ?_⟩
  -- The valid-index filter is countably generated; test all sequences tending to it.
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  have hv : Tendsto (fun N => (s N).1) atTop atTop := tendsto_comap.comp hs
  exact FiniteLawContinuity.mu_tendsto_of_valid_parameters β
    (fun N => ⟨βN (s N).1, (s N).2.1⟩) lam
    (fun N => ⟨lamN (s N).1, (s N).2.2⟩)
    (hβ.comp hv) (fun i => (hlam i).comp hv)
    (fun N => μN (s N)) μ (fun N => hμN (s N)) hμ

end KPZHorizon
