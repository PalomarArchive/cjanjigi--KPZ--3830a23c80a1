module

public import KPZErgodicity.Main.Busemann.CesaroFuturePair
public import KPZErgodicity.Main.Busemann.CesaroFuturePairErgodic
public import KPZErgodicity.Main.Busemann.CesaroWindowGlue
public import KPZErgodicity.Main.Green.StationaryBusemannRationalLaw
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedFuturePair

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The sequence filter is nontrivial when the starting times tend to minus infinity,
using the definition of `cesaroSequenceFilter` (`eq:weaklim`). -/
theorem cesaroSequenceFilter_neBot (S : ℕ → ℝ) (hS : Tendsto S atTop atBot) (T : ℝ) :
    NeBot (cesaroSequenceFilter S T) := by
  classical
  -- Lift the eventually admissible starts to the cutoff subtype.
  have h : ∀ᶠ n in atTop, S n < T := hS (eventually_lt_atBot T)
  let lift : ℕ → Set.Iio T := fun n => if hn : S n < T then ⟨S n, hn⟩ else ⟨T - 1, sub_lt_self T zero_lt_one⟩
  have heq : (fun n => (lift n : ℝ)) =ᶠ[atTop] S := by
    filter_upwards [h] with n hn
    simp only [lift, dite_eq_left hn]
  -- The lifted sequence has the same image filter, and subtype coercion is injective.
  have hm : Filter.map S atTop = Filter.map Subtype.val (Filter.map lift atTop) := by
    rw [Filter.map_map]
    exact (Filter.map_congr heq).symm
  rw [cesaroSequenceFilter, hm, Filter.comap_map Subtype.val_injective]
  infer_instance

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

private theorem continuous_extendedFutureRestriction {Ω : Type*} [TopologicalSpace Ω]
    (D : Set ℝ) (T : ℝ) :
    Continuous (extendedFutureRestriction (Ω := Ω) D T) := by
  -- Evaluate each slope coordinate and precompose with the continuous endpoint inclusion.
  apply continuous_fst.prodMk
  apply continuous_pi
  intro lam
  let f : C(BrownianFuturePoint T × BrownianFuturePoint T, (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)), by fun_prop⟩
  change Continuous (fun p : ExtendedSpace Ω D => (p.2 lam).comp f)
  exact (ContinuousMap.continuous_precomp f).comp ((continuous_apply lam).comp continuous_snd)

/-- The base marginal of each weak limit window is the fixed base law, by
`finiteStartCesaroLaw_map_fst` and bounded-continuous separation (`eq:weaklim`). -/
theorem cesaro_limit_window_map_fst
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S) :
    (ν.map (extendedFutureRestriction D T)).map Prod.fst = P.1 := by
  classical
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : IsProbabilityMeasure P.1 := P.property.1
  let : NeBot (cesaroSequenceFilter S T) := cesaroSequenceFilter_neBot S hS T
  let μ := ν.map (extendedFutureRestriction D T)
  let : IsFiniteMeasure μ := ν.isFiniteMeasure_map _
  let : IsFiniteMeasure (μ.map Prod.fst) := μ.isFiniteMeasure_map _
  -- Separate the finite measures using bounded continuous tests.
  apply congrArg Subtype.val (FiniteMeasure.ext_of_forall_integral_eq (μ := ⟨μ.map Prod.fst, inferInstance⟩) (ν := ⟨P.1, inferInstance⟩) ?_)
  intro f
  let b := f.compContinuous (ContinuousMap.fst : C(FiniteStartLawSpace HermiteSobolev.HDual D T, HermiteSobolev.HDual))
  -- Pull back a test by the base projection and compare its constant expectations.
  have hl := (hweak b).2.2
  have hc : ∀ R : Set.Iio T, (∫ q, b q ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R) = ∫ x, f x ∂P.1 := by
    intro R
    calc
      _ = ∫ x, f x ∂(finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R).map Prod.fst :=
        (integral_map measurable_fst.aemeasurable f.measurable.aestronglyMeasurable).symm
      _ = _ := by rw [finiteStartCesaroLaw_map_fst]
  have hlconst : Tendsto (fun R : Set.Iio T => ∫ q, b q ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R) (cesaroSequenceFilter S T) (𝓝 (∫ x, f x ∂P.1)) := by
    simp_rw [hc]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hl hlconst
  change (∫ x, f x ∂μ.map Prod.fst) = ∫ x, f x ∂P.1
  calc
    _ = ∫ q, b q ∂μ := integral_map measurable_fst.aemeasurable f.measurable.aestronglyMeasurable
    _ = _ := heq

/-- The weak limit has the original noise marginal, by
`cesaro_limit_window_map_fst` and the projection in `extendedFutureRestriction`. -/
theorem cesaro_limit_map_extendedBase
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S) :
    ν.map extendedBase = P.1 := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Restriction to a future window is continuous and keeps the base coordinate.
  have hcont := continuous_extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T
  have hm := cesaro_limit_window_map_fst ι P BM D T U hreadout hkernel ν S hS hweak
  rw [Measure.map_map measurable_fst hcont.measurable] at hm
  exact hm

/-- The base projection preserves the completed probability spaces, by
`cesaro_limit_map_extendedBase` and `measure_preserving_completion`. -/
theorem cesaro_limit_completed_base
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S) :
    @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D) HermiteSobolev.HDual
      (extendedSigma ν) (HermiteSobolev.completedSigma P.1) extendedBase
      (extendedProbability ν) (HermiteSobolev.completedMeasure P.1) := by
  -- Complete the measurable projection after identifying its original law.
  exact measure_preserving_completion ⟨measurable_fst,
    cesaro_limit_map_extendedBase ι P BM D T U hreadout hkernel ν S hS hweak⟩

/-- The limit future pair has the terminal-start law, by
`map_futurePair_eq_of_integral_tendsto` and `finiteStartCesaroLaw_map_futurePair`. -/
theorem cesaro_limit_map_futurePair
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S) (lam : D) :
    ν.map (extendedFuturePair Z T lam) =
      (P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
        finiteStartIncrements T T le_rfl (U (T, lam) p))) := by
  classical
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : IsProbabilityMeasure P.1 := P.property.1
  let : NeBot (cesaroSequenceFilter S T) := cesaroSequenceFilter_neBot S hS T
  let μ := ν.map (extendedFutureRestriction D T)
  let : IsProbabilityMeasure μ := by
    have hc := continuous_extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T
    exact (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance
  let : LocallyCompactSpace GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain T) :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  let G := fun ω => brownianFutureGreen (Z ω) T
  let H : C((D → FiniteStartIncrementPath T), FiniteStartIncrementPath T) := ⟨fun v => v lam, continuous_apply lam⟩
  have hG : Measurable G := (measurable_futureGreen_noiseSigma P.1 W Z hZ T).mono
    (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  -- Use the fixed base marginals and fixed finite-window pair laws.
  have hpair := map_futurePair_eq_of_integral_tendsto (cesaroSequenceFilter S T) P.1
    (finiteStartCesaroLaw P.1 BM D T U hreadout hkernel) μ
    ((P.1.prod BM).map (fun p => (brownianFutureGreen (Z p.1) T,
      finiteStartIncrements T T le_rfl (U (T, lam) p))))
    (fun R => finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel R)
    (fun R => finiteStartCesaroLaw_map_fst P.1 BM D T U hreadout hkernel R)
    (cesaro_limit_window_map_fst ι P BM D T U hreadout hkernel ν S hS hweak) G hG H
    (fun b => (hweak b).2.2)
    (Filter.Eventually.of_forall (fun R => finiteStartCesaroLaw_map_futurePair P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel R lam))
  have hc := continuous_extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T
  have hp : Measurable (fun q : FiniteStartLawSpace HermiteSobolev.HDual D T => (G q.1, H q.2)) :=
    (hG.comp measurable_fst).prodMk (H.continuous.measurable.comp measurable_snd)
  -- Composition with the window restriction is the frozen future pair.
  rw [Measure.map_map hp hc.measurable] at hpair
  exact hpair

/-- The limit future pair has every deterministic start law and inherits spatial
preservation and ergodicity from `finite_start_joint_future_law_provider`,
`terminal_start_futurePair_measurePreserving`, and
`terminal_start_futurePair_spatially_ergodic`. -/
theorem cesaro_limit_futurePair_properties
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ Q : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
    (hkernel : Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout Q)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (Sseq : ℕ → ℝ) (hSseq : Tendsto Sseq atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν Sseq)
    (lam : D) :
    (∀ (S : ℝ) (hST : S ≤ T), IdentDistrib (extendedFuturePair Z T lam)
      (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM)) ∧
    (∀ z : ℝ, MeasurePreserving (futurePairSpatialTranslation T z)
      (ν.map (extendedFuturePair Z T lam)) (ν.map (extendedFuturePair Z T lam))) ∧
    is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam)) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : IsProbabilityMeasure P.1 := P.property.1
  have hlaw := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D T U hU hreadout hkernel ν Sseq hSseq hweak lam
  have hc := continuous_extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T
  have hg : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
    (measurable_futureGreen_noiseSigma P.1 W Z hZ T).mono
      (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  have hm : Measurable (extendedFuturePair Z T lam) :=
    (hg.comp measurable_fst).prodMk (((measurable_pi_apply lam).comp measurable_snd).comp hc.measurable)
  -- Compose the limit law with the symmetric finite-start joint law.
  refine ⟨?_, ?_, ?_⟩
  · intro S hST
    have hj := finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM lam S T hST
      (fun p => U (S, lam) p) (fun p => U (T, lam) p) (hU S lam) (hU T lam)
    exact (IdentDistrib.mk hm.aemeasurable hj.aemeasurable_snd hlaw).trans hj.symm
  · -- Transfer all real spatial shifts through equality of laws.
    intro z
    rw [hlaw]
    exact terminal_start_futurePair_measurePreserving ι V R P W hW hrecall Z hZ BM hBM lam T
      (fun p => U (T, lam) p) (hU T lam) z
  · -- Transfer the frozen ergodicity predicate through the same equality.
    rw [hlaw]
    exact terminal_start_futurePair_spatially_ergodic ι V R P W hW hrecall Z hZ BM hBM lam T
      (fun p => U (T, lam) p) (hU T lam)

end KPZErgodicity
end
