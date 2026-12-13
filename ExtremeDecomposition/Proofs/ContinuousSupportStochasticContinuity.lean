module

public import ExtremeDecomposition.Proofs.ContinuousSupportStochasticContinuityAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Continuous rational support forces mean-square continuity of every bounded
continuous observation in the prescribed stationary Markov law. This is the Q2
completion of Dynkin §9.2 and §12.1: rational prediction gives a separable
Hilbert-space orbit, measurable semigroup tests give measurable distances, and
Steinhaus turns positive-measure small-distance sets into neighborhoods of zero. -/
theorem realTime_squared_increment_tendsto_zero_of_rational_support {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : realTimeStationaryMarkovLaws p)
    (hD : (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (Set.range (continuousPathSkeleton (E := E))) = 1)
    (b : BoundedContinuousFunction E ℝ) :
    (∀ t : ℝ, Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω t) - b (ω 0)) ^ 2) (P.val : Measure _)) ∧
      Tendsto (fun t : ℝ => ∫ ω : ProcessPath (fun _ : ℝ => E),
        (b (ω t) - b (ω 0)) ^ 2 ∂(P.val : Measure _))
        (𝓝 0) (𝓝 0) := by
  classical
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P.val
  let ν : Measure (ProcessPath (fun _ : ℚ => E)) := μ.map rationalSkeleton
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hsk : Measurable (rationalSkeleton (E := E)) := rationalSkeleton_measurable_provider
  have hmp : MeasurePreserving rationalSkeleton μ ν := ⟨hsk, rfl⟩
  let J : Lp ℝ 2 ν → Lp ℝ 2 μ := Lp.compMeasurePreserving rationalSkeleton hmp
  let F (t : ℝ) : Lp ℝ 2 μ :=
    (realTime_observation_memLp_two P.val b t).toLp (fun ω => b (ω t))
  -- Every real observation belongs to the image of the separable rational L².
  have hJ : Continuous J :=
    (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 2) hmp).continuous
  have hsub : range F ⊆ range J := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨g, hgm, hgt⟩ := realTime_observation_has_rational_version p P hD b t
    have hgcomp : MemLp (g ∘ rationalSkeleton) 2 μ :=
      (memLp_congr_ae hgt).mp (realTime_observation_memLp_two P.val b t)
    have hg : MemLp g 2 ν :=
      (memLp_map_measure_iff hgm.aestronglyMeasurable hsk.aemeasurable).mpr hgcomp
    refine ⟨hg.toLp g, ?_⟩
    dsimp only [J, F]
    rw [Lp.toLp_compMeasurePreserving]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr hgt.symm
  have hsep : TopologicalSpace.IsSeparable (range F) :=
    (TopologicalSpace.isSeparable_range hJ).mono hsub
  -- Stationarity identifies all pair distances with distances from time zero.
  have hsq (s t : ℝ) : dist (F s) (F t) ^ 2 =
      ∫ ω : ProcessPath (fun _ : ℝ => E), (b (ω s) - b (ω t)) ^ 2 ∂μ :=
    (dist_toLp_observation_sq μ _ _ (realTime_observation_memLp_two P.val b s)
      (realTime_observation_memLp_two P.val b t)).2
  have hshift (s t : ℝ) : dist (F s) (F t) = dist (F (s - t)) (F 0) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hsq, hsq]
    exact (realTime_integral_squared_increment_translate p P b s t).2.2
  -- The two-time Markov formula gives measurability without joint raw evaluation.
  have hmeas : Measurable (fun t => dist (F t) (F 0)) := by
    have hm := (realTime_squared_increment_measurable p hp P b).2.sqrt
    convert hm using 1
    ext t
    rw [← hsq, Real.sqrt_sq (dist_nonneg)]
  -- Positive measure and Steinhaus give continuity of the orbit distance.
  have hdist := tendsto_dist_zero_of_separable_orbit F hsep hshift hmeas
  refine ⟨fun t => realTime_integrable_squared_increment P.val b 0 t, ?_⟩
  have hlim := hdist.pow 2
  simpa only [zero_pow (by decide : 2 ≠ 0), hsq] using hlim

end ExtremeDecomposition

end
