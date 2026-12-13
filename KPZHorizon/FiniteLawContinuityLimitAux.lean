module

public import KPZHorizon.FiniteLawContinuity
public import KPZHorizon.ConsistencyLaw

@[expose] public section

/-! # Brownian marginal tightness for finite horizon laws

H, Lemma 2.5, `lem:mubetaweak`: scalar output laws and their tightness.
Singleton subvector consistency identifies each output coordinate as Brownian.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon.FiniteLawContinuity

/-- H `lem:mubetaweak`: singleton subvector consistency identifies each
output coordinate as Brownian. -/
theorem mu_coordinate_brownian
    (β : PositiveTemperature) {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure (Fin k → PinnedPath)) (hμ : is_mu β lam μ) (i : Fin k) :
    PathLaws.is_two_sided_brownian_with_drift (fun Y => (Y i).1) μ 1 (lam.1 i) := by
  -- Select just the requested coordinate, retaining its drift.
  let e : Fin 1 ↪o Fin k :=
    ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩,
      fun {_ _} => ⟨fun _ => le_of_eq (Subsingleton.elim _ _), fun _ => le_rfl⟩⟩
  have h := mu_singleton_brownian β (subvectorDrifts lam e)
    (μ.map (pathSubvector e)) (mu_subvector_provider β lam μ hμ e)
  exact (brownian_map_iff μ (pathSubvector e) (measurable_pathSubvector e)
    (fun Y : Fin 1 → PinnedPath => (Y 0).1)
    (measurable_subtype_coe.comp (measurable_pi_apply 0)) 1 (lam.1 i)).mp h

/-- H `lem:mubetaweak`: Brownian path laws with converging drifts converge
on the whole line, by coupling them through their common centered path law. -/
theorem brownian_law_tendsto (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ))
    (P : ProbabilityMeasure C(ℝ, ℝ)) (a : ℝ) (aN : ℕ → ℝ)
    (ha : Tendsto aN atTop (𝓝 a))
    (hQ : ∀ N, PathLaws.is_two_sided_brownian_with_drift id (Q N) 1 (aN N))
    (hP : PathLaws.is_two_sided_brownian_with_drift id P 1 a) :
    Tendsto Q atTop (𝓝 P) := by
  let T : ℕ → C(ℝ, ℝ) → C(ℝ, ℝ) :=
    fun N f => f + PathLaws.linearDriftPath (aN N - a)
  have mT (N : ℕ) : Measurable (T N) := measurable_id.add_const _
  have hshift (N : ℕ) : PathLaws.is_two_sided_brownian_with_drift (T N) P 1 (aN N) := by
    refine ⟨zero_lt_one, ?_⟩
    -- Centering the shifted path gives the original centered Brownian path.
    apply hP.2.congr_paths
    exact Eventually.of_forall fun f => by
      ext x
      change (Real.sqrt 1)⁻¹ * (f x - a * x) =
        (Real.sqrt 1)⁻¹ * (f x + (aN N - a) * x - aN N * x)
      ring
  have he (N : ℕ) : P.toMeasure.map (T N) = (Q N).toMeasure := by
    have hi := PathLaws.identDistrib_two_sided_brownian_with_drift_provider
      P.toMeasure (Q N).toMeasure (T N) id 1 (aN N) (hshift N) (hQ N)
    simpa only [Measure.map_id] using hi.map_eq
  have hc (f : C(ℝ, ℝ)) : Tendsto (fun N => T N f) atTop (𝓝 f) := by
    -- The linear drift perturbation tends to zero in the compact-open topology.
    have hd : Continuous (fun c : ℝ => PathLaws.linearDriftPath c) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst.mul continuous_snd
    have hz := (hd.tendsto (a - a)).comp (ha.sub_const a)
    have hadd := (tendsto_const_nhds (x := f)).add hz
    have hzero : PathLaws.linearDriftPath 0 = 0 := by
      ext x
      exact zero_mul x
    simpa only [sub_self, hzero, add_zero, Function.comp_def, T] using hadd
  have hconv := tendstoInDistribution_of_ae_tendsto (μ' := P.toMeasure)
    (fun N => (mT N).aemeasurable) measurable_id.aemeasurable
    (Eventually.of_forall hc)
  have heP : (⟨P.toMeasure.map id, inferInstance⟩ : ProbabilityMeasure C(ℝ, ℝ)) = P :=
    Subtype.ext (Measure.map_id)
  have heQ (N : ℕ) : (⟨P.toMeasure.map (T N), inferInstance⟩ :
      ProbabilityMeasure C(ℝ, ℝ)) = Q N := Subtype.ext (he N)
  simpa only [heQ, heP] using hconv.tendsto

/-- H `lem:mubetaweak`: a convergent sequence of Brownian drifts gives
tight laws on each compact exhaustion window. -/
theorem tight_brownian_windows (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ))
    (P : ProbabilityMeasure C(ℝ, ℝ)) (a : ℝ) (aN : ℕ → ℝ)
    (ha : Tendsto aN atTop (𝓝 a))
    (hQ : ∀ N, PathLaws.is_two_sided_brownian_with_drift id (Q N) 1 (aN N))
    (hP : PathLaws.is_two_sided_brownian_with_drift id P 1 a) (m : ℕ) :
    IsTightMeasureSet (Set.range (fun N =>
      ((Q N).map (PathLaws.WholeLine.restrictToWindow m)).toMeasure)) := by
  have ht := brownian_law_tendsto Q P a aN ha hQ hP
  have hw := (ProbabilityMeasure.continuous_map
    (PathLaws.WholeLine.continuous_restrictToWindow_provider m)).continuousAt.tendsto.comp ht
  -- A convergent sequence of probability laws has compact closure and is tight.
  have hc := hw.isCompact_insert_range
  have hclosure : IsCompact (closure (Set.range
      (fun N => (Q N).map (PathLaws.WholeLine.restrictToWindow m)))) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hc.isClosed)
  have h := isTightMeasureSet_of_isCompact_closure hclosure
  simpa only [Set.range, Set.mem_ofPred_eq, exists_exists_eq_and] using h

end KPZHorizon.FiniteLawContinuity
