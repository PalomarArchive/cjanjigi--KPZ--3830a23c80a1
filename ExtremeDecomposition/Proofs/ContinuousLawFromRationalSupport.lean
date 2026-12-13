module

public import ExtremeDecomposition.Proofs.ContinuousSupportStochasticContinuity
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathToProductMeasurable
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathShiftJointlyMeasurable
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem ae_observation_eq_reconstruction {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : realTimeStationaryMarkovLaws p)
    (hD : (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (range (continuousPathSkeleton (E := E))) = 1)
    (R : ProcessPath (fun _ : ℝ => E) → ContinuousMarkovPath E) (hR : Measurable R)
    (hRq : ∀ᵐ ω ∂(P.val : Measure _), continuousPathSkeleton (R ω) = rationalSkeleton ω)
    (b : BoundedContinuousFunction E ℝ) (t : ℝ) :
    (fun ω => b (R ω t)) =ᵐ[(P.val : Measure _)] (fun ω => b (ω t)) := by
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  let F (n : ℕ) (ω : ProcessPath (fun _ : ℝ => E)) :=
    (b (ω (u n : ℝ)) - b (ω t)) ^ 2
  let G (ω : ProcessPath (fun _ : ℝ => E)) := (b (R ω t) - b (ω t)) ^ 2
  have hFm (n : ℕ) : Measurable (F n) :=
    ((b.continuous.measurable.comp (measurable_pi_apply (u n : ℝ))).sub
      (b.continuous.measurable.comp (measurable_pi_apply t))).pow_const 2
  have hGm : Measurable G :=
    ((b.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp hR)).sub
      (b.continuous.measurable.comp (measurable_pi_apply t))).pow_const 2
  have hbound (x y : E) : ‖(b x - b y) ^ 2‖ ≤ (2 * ‖b‖) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [dist_eq_norm] using b.dist_le_two_norm x y) 2
  -- Continuous reconstruction identifies the pointwise limit of rational increments.
  have hlim : ∀ᵐ ω ∂(P.val : Measure _),
      Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hRq] with ω hω
    have hpath := (b.continuous.comp (R ω).continuous).continuousAt.tendsto.comp hu
    have heq (n : ℕ) : b (ω (u n : ℝ)) = b (R ω (u n : ℝ)) :=
      congrArg b (congrFun hω (u n)).symm
    exact ((hpath.congr' (Eventually.of_forall fun n => (heq n).symm)).sub
      tendsto_const_nhds).pow 2
  have hdom := tendsto_integral_of_dominated_convergence
    (fun _ => (2 * ‖b‖) ^ 2) (fun n => (hFm n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => hbound _ _) hlim
  -- Stochastic continuity and stationarity give zero as the same mean-square limit.
  have hzero : Tendsto (fun n => ∫ ω, F n ω ∂(P.val : Measure _)) atTop (𝓝 0) := by
    have hgap : Tendsto (fun n => (u n : ℝ) - t) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub_const t
    have hc := (realTime_squared_increment_tendsto_zero_of_rational_support p hp P hD b).2
    have heq (n : ℕ) : (∫ ω, F n ω ∂(P.val : Measure _)) =
        ∫ ω : ProcessPath (fun _ : ℝ => E),
          (b (ω ((u n : ℝ) - t)) - b (ω 0)) ^ 2 ∂(P.val : Measure _) :=
      (realTime_integral_squared_increment_translate p P b (u n) t).2.2
    exact (hc.comp hgap).congr' (Eventually.of_forall fun n => (heq n).symm)
  have hGi : Integrable G (P.val : Measure _) :=
    (integrable_const ((2 * ‖b‖) ^ 2)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun ω => hbound _ _)
  have hGzero : G =ᵐ[(P.val : Measure _)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hGi).mp
      (tendsto_nhds_unique hdom hzero)
  filter_upwards [hGzero] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private theorem ae_coordinate_eq_reconstruction {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : realTimeStationaryMarkovLaws p)
    (hD : (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (range (continuousPathSkeleton (E := E))) = 1)
    (R : ProcessPath (fun _ : ℝ => E) → ContinuousMarkovPath E) (hR : Measurable R)
    (hRq : ∀ᵐ ω ∂(P.val : Measure _), continuousPathSkeleton (R ω) = rationalSkeleton ω)
    (t : ℝ) : (fun ω => R ω t) =ᵐ[(P.val : Measure _)] (fun ω => ω t) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hDc.to_subtype
  -- Clipped distances to a countable dense set separate the state-space points.
  let b (d : D) : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (dist x d.val) 1)
      ((continuous_id.dist continuous_const).min continuous_const) 1
      (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
                   exact min_le_right _ _)
  have htests : ∀ᵐ ω ∂(P.val : Measure _), ∀ d : D, b d (R ω t) = b d (ω t) :=
    ae_all_iff.mpr fun d => ae_observation_eq_reconstruction p hp P hD R hR hRq (b d) t
  filter_upwards [htests] with ω hω
  have hall : (fun d : E => min (dist (R ω t) d) 1) =
      (fun d : E => min (dist (ω t) d) 1) := by
    apply Continuous.ext_on hDd ((continuous_const.dist continuous_id).min continuous_const)
      ((continuous_const.dist continuous_id).min continuous_const)
    intro d hd
    exact hω ⟨d, hd⟩
  have hdist := congrFun hall (ω t)
  simp only [dist_self, min_eq_left zero_le_one] at hdist
  apply eq_of_dist_eq_zero
  by_contra hn
  have hpos : 0 < min (dist (R ω t) (ω t)) 1 :=
    lt_min (lt_of_le_of_ne dist_nonneg (Ne.symm hn)) zero_lt_one
  exact (ne_of_gt hpos) hdist

/-- A stationary raw Markov law whose rational skeleton extends continuously
is the product image of a stationary continuous-path law. This is the Q2
continuous-path completion of Dynkin §9.2 and §12.1: reconstruct on rational
support, identify each real observation, and transport the real shifts. -/
theorem exists_continuousLaw_of_rational_support {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : realTimeStationaryMarkovLaws p)
    (hD : (P.val.map rationalSkeleton : Measure (ProcessPath (fun _ : ℚ => E)))
      (Set.range (continuousPathSkeleton (E := E))) = 1) :
    ∃ Q : continuousStationaryMarkovLaws p, Q.val.map continuousPathToProduct = P.val := by
  classical
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P.val
  let ν : Measure (ProcessPath (fun _ : ℚ => E)) := P.val.map rationalSkeleton
  have he := continuousPathSkeleton_measurableEmbedding (E := E)
  have hfull := realTime_ae_rationalSkeleton_mem_continuous_range P.val hD
  obtain ⟨ω, hω⟩ := hfull.exists
  obtain ⟨c, _⟩ := hω
  have : Nonempty (ContinuousMarkovPath E) := ⟨c⟩
  let R := he.invFun ∘ rationalSkeleton
  have hR : Measurable R := he.measurable_invFun.comp rationalSkeleton_measurable_provider
  have hRq : ∀ᵐ ω ∂μ, continuousPathSkeleton (R ω) = rationalSkeleton ω := by
    filter_upwards [hfull] with ω hω
    obtain ⟨c, hc⟩ := hω
    change continuousPathSkeleton (he.invFun (rationalSkeleton ω)) = rationalSkeleton ω
    rw [← hc, he.leftInverse_invFun c]
  -- Comap the skeleton law along its Borel embedding; full support gives mass one.
  let ρ : Measure (ContinuousMarkovPath E) := ν.comap continuousPathSkeleton
  have hρprob : IsProbabilityMeasure ρ := by
    constructor
    change ν.comap continuousPathSkeleton univ = 1
    rw [he.comap_apply, image_univ]
    exact hD
  let Q : ProbabilityMeasure (ContinuousMarkovPath E) := ⟨ρ, hρprob⟩
  have hνfull : ∀ᵐ z ∂ν, z ∈ range (continuousPathSkeleton (E := E)) :=
    (mem_ae_iff_prob_eq_one he.measurableSet_range).mpr hD
  have hQsk : ρ.map continuousPathSkeleton = ν := by
    rw [he.map_comap, Measure.restrict_eq_self_of_ae_mem hνfull]
  have hQR : ρ = μ.map R := by
    apply he.map_injective
    rw [hQsk, Measure.map_map he.measurable hR]
    exact (Measure.map_congr hRq).symm
  -- Finite intersections of the fixed-time identifications give raw cylinder equality.
  have hprod := continuousPathToProduct_measurable_provider (E := E)
  have hraw : Q.map continuousPathToProduct = P.val := by
    apply eq_of_ordered_cylinder_eq
    intro ts _ A hA
    have hB : MeasurableSet {ω : ProcessPath (fun _ : ℝ => E) | ∀ t ∈ ts, ω t ∈ A t} := by
      simpa only [Set.ofPred_forall, List.mem_toFinset, Finset.mem_coe, Set.preimage] using
        (MeasurableSet.biInter ts.toFinset.countable_toSet fun t _ =>
          (measurable_pi_apply t) (hA t))
    change (ρ.map continuousPathToProduct) _ = μ _
    rw [hQR, Measure.map_map hprod hR, Measure.map_apply (hprod.comp hR) hB]
    apply measure_congr
    have htimes : ∀ᵐ ω ∂μ, ∀ t ∈ ts, R ω t = ω t := by
      simpa only [Finset.mem_coe, List.mem_toFinset] using
        ((ae_ball_iff ts.toFinset.countable_toSet).mpr fun t _ =>
          ae_coordinate_eq_reconstruction p hp P hD R hR hRq t)
    filter_upwards [htimes] with ω hω
    change (∀ t ∈ ts, R ω t ∈ A t) = (∀ t ∈ ts, ω t ∈ A t)
    exact propext (forall₂_congr fun t ht => by rw [hω t ht])
  -- Rational coding makes the continuous-law product pushforward injective.
  have hinj : Function.Injective
      (fun m : Measure (ContinuousMarkovPath E) => m.map continuousPathToProduct) := by
    intro m n hmn
    apply he.map_injective
    change m.map (rationalSkeleton ∘ continuousPathToProduct) =
      n.map (rationalSkeleton ∘ continuousPathToProduct)
    have h := congrArg (Measure.map (rationalSkeleton (E := E))) hmn
    simpa only [Measure.map_map rationalSkeleton_measurable_provider hprod] using h
  have hshift (t : ℝ) : MeasurePreserving (continuousPathShift t) ρ ρ := by
    have hθ : Measurable (continuousPathShift (E := E) t) :=
      continuousPathShift_jointly_measurable_provider.comp (measurable_const.prodMk measurable_id)
    refine ⟨hθ, hinj ?_⟩
    change (ρ.map (continuousPathShift t)).map continuousPathToProduct =
      ρ.map continuousPathToProduct
    have hrawμ : ρ.map continuousPathToProduct = μ :=
      congrArg (fun m : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)) =>
        (m : Measure (ProcessPath (fun _ : ℝ => E)))) hraw
    rw [Measure.map_map hprod hθ, hrawμ]
    have hequiv : continuousPathToProduct ∘ continuousPathShift (E := E) t =
        realTimeShift t ∘ continuousPathToProduct := rfl
    rw [hequiv, ← Measure.map_map (P.property.2 t).measurable hprod, hrawμ]
    exact (P.property.2 t).map_eq
  refine ⟨⟨Q, ?_⟩, hraw⟩
  exact ⟨hraw ▸ P.property.1, hshift⟩

end ExtremeDecomposition

end
