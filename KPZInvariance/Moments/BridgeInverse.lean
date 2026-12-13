module

public import KPZInvariance.Frozen.BI.K12BBridgeInverse.BridgeBasisSubspace
public import KPZInvariance.Frozen.BI.K12BBridgeInverse.BridgeBasisSubspaceFiniteDimensional
public import KPZInvariance.Moments.BridgeProjection
public import KPZInvariance.Moments.BridgeInverseAux
public import GaussianAnalysis.Concentration.PositiveMixture
public import PathLaws.Brownian.BridgeOccupation

@[expose] public section

/-!
Concentration and the projection/Fatou passage for bridge inverse
moments, [BI-4.3].

K12a supplies the uniform scalar and Hilbert-gradient second-moment budgets.
A7 supplies the value/gradient good set, convex-log distance estimate, Gaussian
concentration and Fatou theorem. The conclusions below instantiate that route
without assuming any of its intermediate estimates. K12c consumes the bridge
bound and joint endpoint measurability for the subsequent Jensen transfer.

The literal partition is extended nonnegative valued. Its real inverse power
appears only together with almost-sure positivity and finiteness. The scalar
projection limits are measurable versions with the accepted integrable-section
graphs, rather than globally named real partition formulas.
-/

open MeasureTheory ProbabilityTheory Set InnerProductSpace Filter
open scoped NNReal ENNReal Topology

universe u v

namespace KPZInvariance

/-! ### Definitions, [BI-4.3] -/



/-- Concentration gives the uniform inverse moments of the finite-coordinate
bridge mixtures `z_m`. The constant is chosen before scale, endpoints and
dimension. K12a supplies the scalar and gradient budgets; A7 obtains the closed
good set by Cauchy--Schwarz and Markov, the convex-log tangent estimate, and the
Gaussian distance-tail bound. None of these estimates is a premise. [BI-4.3]. -/
theorem bridge_projected_uniform_inverse_moments_provider
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 →
      ∀ (s : ℝ) (ν : StandardWienerLaw) (x y : ℝ)
        (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        [FiniteDimensional ℝ K],
      ∃ zm : K → ℝ,
        GaussianAnalysis.IsGaussianExponentialMixture
          (PathLaws.brownianBridgeLaw hT x y ν.1 :
            Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          (projectedBridgeKernel φ ε s T K) zm ∧
        (∀ q, 0 < zm q) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zm ∧
        ConvexOn ℝ univ (fun q => Real.log (zm q)) ∧
        Integrable (fun q => zm q ^ (-p)) (stdGaussian K) ∧
        (∫ q, zm q ^ (-p) ∂stdGaussian K) ≤ C := by
  -- K12A fixes both second-moment budgets before the projection and scale.
  obtain ⟨C2, Cgrad, hC2, hCgrad, hbudgets⟩ :=
    bridge_projected_uniform_moments_provider φ T hT
  obtain ⟨C, hC, hnegative⟩ :=
    GaussianAnalysis.uniform_integral_negative_rpow_gaussianExponentialMixture_provider
      C2 Cgrad p hC2 hCgrad hp
  refine ⟨C, hC, ?_⟩
  intro ε hε s ν x y K _
  obtain ⟨zm, hzm, hpos, hs, _, _, _, hsq, hgrad, _, hsecond, hgradient⟩ :=
    hbudgets ε hε s ν x y K
  have hk := projectedBridgeKernel_measurable_bound_provider φ ε s T K
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let R := Real.sqrt ((T : ℝ) * φ.covariance ε 0)
  -- A7 supplies smooth log-convexity and the good-set concentration argument.
  obtain ⟨z0, hz0, _, _, _, hconv⟩ :=
    GaussianAnalysis.exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider
      μ (projectedBridgeKernel φ ε s T K) hk.1 R (Real.sqrt_nonneg _) hk.2
  have he : z0 = zm := funext fun q => (hz0 q).2.trans (hzm q).2.symm
  have hmoment := hnegative K _ μ (projectedBridgeKernel φ ε s T K) hk.1
    R (Real.sqrt_nonneg _) hk.2 zm hzm hsq hsecond hgrad hgradient
  exact ⟨zm, hzm, hpos, hs, he ▸ hconv, hmoment⟩

/-- The basis-prefix projections converge strongly, as required in the
projection-limit step of [BI-4.3]. -/
theorem bridgeBasisSubspace_starProjection_tendsto {ι : Type*} [Encodable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    Tendsto (fun m => (bridgeBasisSubspace b m).starProjection h) atTop (𝓝 h) := by
  classical
  -- Reindex the Hilbert expansion in the same decoded order as the prefixes.
  let v (m : ℕ) := match Encodable.decode₂ ι m with
    | none => (0 : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    | some i => inner ℝ (b i) h • b i
  have hvsum : HasSum v h := by
    apply ((@Encodable.encode_injective ι _).hasSum_iff (fun m hm => ?_)).mp
    · have heq : v ∘ Encodable.encode = fun i => b.repr h i • b i := by
        funext i
        simp only [Function.comp_apply, v, Encodable.decode₂_encode, b.repr_apply_apply]
      rw [heq]
      exact b.hasSum_repr h
    · have hd : Encodable.decode₂ ι m = none := by
        exact Option.eq_none_iff_forall_not_mem.mpr fun i hi =>
          hm ⟨i, Encodable.mem_decode₂.mp hi⟩
      simp only [v, hd]
  have hmem (m : ℕ) : (∑ j ∈ Finset.range m, v j) ∈ bridgeBasisSubspace b m := by
    apply Submodule.sum_mem
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hbmem : (match Encodable.decode₂ ι j with
      | none => (0 : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      | some i => b i) ∈ bridgeBasisSubspace b m :=
      Submodule.subset_span ⟨⟨j, hjm⟩, rfl⟩
    cases hd : Encodable.decode₂ ι j with
    | none => simp only [v, hd]; exact Submodule.zero_mem _
    | some i =>
      simp only [hd] at hbmem
      simpa only [v, hd] using Submodule.smul_mem (bridgeBasisSubspace b m) (inner ℝ (b i) h) hbmem
  -- Orthogonal projection is at least as close as each finite partial sum.
  have hle (m : ℕ) : ‖h - (bridgeBasisSubspace b m).starProjection h‖ ≤
      ‖h - ∑ j ∈ Finset.range m, v j‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le_of_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
      ⟨_, hmem m⟩ le_rfl
  have hn := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => h) atTop (𝓝 h)).sub
        hvsum.tendsto_sum_nat).norm) (fun _ => norm_nonneg _)
    hle
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self, norm_zero, norm_sub_rev] using hn

/-- The actual projected Wick bridge mixtures converge in noise `L²` to the
literal bridge partition, with an almost-sure subsequence for Fatou. The scalar
versions have the full integrable-section graphs. The proof uses the Wick
square-distance identity, the fixed kernel norm, dominated convergence over
bridge paths, and Jensen. No convergence premise is added. [BI-4.3]. -/
theorem bridge_projection_tendsto_L2_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    ∃ (z : Ω → ℝ) (zm : ℕ → Ω → ℝ),
      GaussianAnalysis.IsWickMixture P Wb μ (pathKernel φ ε s T) z ∧
      (∀ m, GaussianAnalysis.IsWickMixture P Wb μ
        (fun X => ((projectedBridgeKernel φ ε s T (bridgeBasisSubspace b m) X :
          bridgeBasisSubspace b m) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (zm m)) ∧
      Measurable z ∧ (∀ m, Measurable (zm m)) ∧
      (∀ᵐ ω ∂P, 0 < z ω ∧
        0 < bridgePartition b W φ ε s T hT ν x y ω ∧
        bridgePartition b W φ ε s T hT ν x y ω < ⊤ ∧
        ENNReal.ofReal (z ω) = bridgePartition b W φ ε s T hT ν x y ω) ∧
      (∀ m, ∀ᵐ ω ∂P, 0 < zm m ω) ∧
      MemLp z 2 P ∧ (∀ m, MemLp (zm m) 2 P) ∧
      (∀ m, Integrable (fun ω => (zm m ω - z ω) ^ 2) P) ∧
      Tendsto (fun m => ∫ ω, (zm m ω - z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => zm (q n) ω) atTop (𝓝 (z ω)) := by
  classical
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let Wb := GaussianAnalysis.basisSeriesRepresentative b W
  let k := pathKernel φ ε s T
  let km := fun m X => (bridgeBasisSubspace b m).starProjection (k X)
  have hj := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W
    (fun i => hW.1 (b i))
  -- The joint representative retains the isonormal finite-dimensional laws.
  have hw := GaussianAnalysis.isIsonormalProcess_basisSeriesRepresentative P W hW b
  have hk : Measurable k := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
  let R := Real.sqrt ((T : ℝ) * φ.covariance ε 0)
  have hkb (X) : ‖k X‖ ≤ R := by
    have hn := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
    dsimp only [k, R]
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  have hkm (m) : Measurable (km m) :=
    (bridgeBasisSubspace b m).starProjection.continuous.measurable.comp hk
  have hkmb (m) (X) : ‖km m X‖ ≤ R :=
    ((bridgeBasisSubspace b m).norm_starProjection_apply_le _).trans (hkb X)
  -- K12A supplies a positive measurable version of the literal partition.
  obtain ⟨z, M, hz, _, hzm, _, hpos, _, hzL, _⟩ :=
    bridge_wick_moments_provider P W hW b φ ε s T hT ν x y
  -- Choose measurable versions of all finite projected Wick mixtures.
  have hex (m) : ∃ zm : Ω → ℝ,
      GaussianAnalysis.IsWickMixture P Wb μ (km m) zm ∧
      Measurable zm ∧ (∀ᵐ ω ∂P, 0 < zm ω) ∧ MemLp zm 2 P := by
    obtain ⟨v, hv, hi, hvL, _⟩ :=
      GaussianAnalysis.integral_wick_mixture_and_sq_provider P Wb hw hj μ (km m)
        (hkm m) R (Real.sqrt_nonneg _) (hkmb m)
    let v' := hi.aestronglyMeasurable.mk v
    have ev : v =ᵐ[P] v' := hi.aestronglyMeasurable.ae_eq_mk
    refine ⟨v', ?_, hi.aestronglyMeasurable.measurable_mk, ?_, hvL.ae_eq ev⟩
    · filter_upwards [hv, ev] with ω hω eω
      exact ⟨hω.1, eω.symm.trans hω.2⟩
    · filter_upwards [hv, ev] with ω hω eω
      rw [← eω, hω.2]
      exact integral_exp_pos hω.1
  choose zm hgraph hmeas hpositive hLp using hex
  -- The Wick distance identity, dominated convergence and Jensen give L² convergence.
  have hconv := wickMixture_starProjection_tendsto_L2 P Wb hw hj μ k hk
    (bridgeBasisSubspace b) R hkb
    (fun X => bridgeBasisSubspace_starProjection_tendsto b (k X))
    z zm hz hgraph hzL hLp
  exact ⟨z, zm, hz, hgraph, hzm, hmeas, hpos, hpositive, hzL, hLp, hconv⟩

/-- Affine bridge interpolation and the joint Wick representative give
endpoint and environment measurability of the literal partition; [BI-4.3]. -/
theorem bridgePartition_joint_measurable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hm : ∀ i : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W i))
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) :
    Measurable (fun a : (ℝ × ℝ) × Ω =>
      bridgePartition b W φ ε s T hT ν a.1.1 a.1.2 a.2) := by
  have hb := (PathLaws.continuous_brownianBridgePath_joint_provider hT).measurable
  have hk := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
  have hw := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W (fun i => hm (b i))
  have hweight : Measurable (fun a : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      ENNReal.ofReal (pathWickWeight b W φ ε s T a.1 a.2)) := by
    exact (((hw.comp ((hk.comp measurable_fst).prodMk measurable_snd)).sub
      (((hk.comp measurable_fst).norm.pow_const 2).div_const 2)).exp).ennreal_ofReal
  have hfull : Measurable (fun a : ((ℝ × ℝ) × Ω) × C(ℝ≥0, ℝ) =>
      ENNReal.ofReal (pathWickWeight b W φ ε s T
        (PathLaws.brownianBridgePath hT a.1.1.1 a.1.1.2 a.2) a.1.2)) :=
    by
      have hf : Measurable (fun a : ((ℝ × ℝ) × Ω) × C(ℝ≥0, ℝ) =>
          (a.1.1, a.2)) := measurable_fst.fst.prodMk measurable_snd
      have hg : Measurable (fun a : ((ℝ × ℝ) × Ω) × C(ℝ≥0, ℝ) =>
          (PathLaws.brownianBridgePath hT a.1.1.1 a.1.1.2 a.2, a.1.2)) :=
        (hb.comp hf).prodMk measurable_fst.snd
      have hout := hweight.comp hg
      exact hout
  have he (a : (ℝ × ℝ) × Ω) : bridgePartition b W φ ε s T hT ν a.1.1 a.1.2 a.2 =
      ∫⁻ X, ENNReal.ofReal (pathWickWeight b W φ ε s T
        (PathLaws.brownianBridgePath hT a.1.1 a.1.2 X) a.2) ∂(ν.1 : Measure _) := by
    unfold bridgePartition PathLaws.brownianBridgeLaw
    rw [ProbabilityMeasure.toMeasure_map]
    have hsec := hweight.comp (measurable_id.prodMk (measurable_const (a := a.2)))
    have heq := lintegral_map (μ := (ν.1 : Measure C(ℝ≥0, ℝ))) hsec
      (PathLaws.measurable_brownianBridgePath hT a.1.1 a.1.2)
    exact heq
  simp_rw [he]
  exact hfull.lintegral_prod_right

/-- The mollified bridge partition `zε(x,y)` is jointly measurable in its
endpoints and environment, finite and positive almost surely at each pair of
endpoints, and has uniform inverse moments. The constant depends only on
`T,p,φ`, before scale, endpoints, time origin, basis and noise realization.
Finite-coordinate concentration and the preceding almost-sure subsequence
supply A7's Fatou premises. K12c uses joint measurability for endpoint Fubini
and this bound for its Jensen transfer. [BI-4.3]. -/
theorem bridge_uniform_inverse_moments_provider
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω), GreensCDRP.IsWhiteNoise P W →
      ∀ (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw),
      Measurable (fun a : (ℝ × ℝ) × Ω =>
        bridgePartition b W φ ε s T hT ν a.1.1 a.1.2 a.2) ∧
      ∀ x y : ℝ,
        (∀ᵐ ω ∂P, 0 < bridgePartition b W φ ε s T hT ν x y ω ∧
          bridgePartition b W φ ε s T hT ν x y ω < ⊤) ∧
        Integrable (fun ω =>
          (bridgePartition b W φ ε s T hT ν x y ω).toReal ^ (-p)) P ∧
        (∫ ω, (bridgePartition b W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) ≤ C := by
  classical
  obtain ⟨C, hC, hfinite⟩ := bridge_projected_uniform_inverse_moments_provider φ T hT p hp
  refine ⟨C, hC, ?_⟩
  intro Ω ι _ _ P _ W hW b ε hε s ν
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  refine ⟨bridgePartition_joint_measurable W hW.1 b φ ε s T hT ν, ?_⟩
  intro x y
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let Wb := GaussianAnalysis.basisSeriesRepresentative b W
  let k := pathKernel φ ε s T
  have hw := GaussianAnalysis.isIsonormalProcess_basisSeriesRepresentative P W hW b
  have hj := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W
    (fun i => hW.1 (b i))
  have hk : Measurable k := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
  obtain ⟨z, zm, _, hgraph, hzmeas, _, hpos, hzmpos, _, _, _, _, q, hq, hqconv⟩ :=
    bridge_projection_tendsto_L2_provider P W hW b φ ε s T hT ν x y
  -- Identify each projected noise mixture with its standard Gaussian coordinates.
  have hmom (m : ℕ) : Integrable (fun ω => zm m ω ^ (-p)) P ∧
      (∫ ω, zm m ω ^ (-p) ∂P) ≤ C := by
    let K := bridgeBasisSubspace b m
    let n := Module.finrank ℝ K
    let e := stdOrthonormalBasis ℝ K
    let B := fun ω => ∑ i, Wb (e i) ω • e i
    have hl : HasLaw B (stdGaussian K) P := GaussianAnalysis.finiteNoiseCoordinates_hasLaw P Wb hw K n e
    obtain ⟨v, hv, _, _, _, hi, hb⟩ := hfinite ε hε s ν x y K
    have he : zm m =ᵐ[P] (fun ω => v (B ω)) :=
      GaussianAnalysis.projected_mixture_scalar_coordinate_graph
        P Wb hw hj μ k hk K n e v hv (zm m) (hgraph m)
    have hepow := he.fun_comp (fun a => a ^ (-p))
    have hi' : Integrable (fun ω => v (B ω) ^ (-p)) P := hl.integrable_comp hi
    have hb' : (∫ ω, v (B ω) ^ (-p) ∂P) ≤ C :=
      (hl.integral_comp hi.aestronglyMeasurable).trans_le hb
    exact ⟨hi'.congr hepow.symm, (integral_congr_ae hepow).trans_le hb'⟩
  -- Fatou preserves the dimension-free bound on the almost-sure subsequence.
  have hf := GaussianAnalysis.ae_pos_and_integral_negative_rpow_le_of_ae_tendsto_provider
    P (fun n => zm (q n)) z hzmeas (fun n => hzmpos (q n)) hqconv p C hp
      (fun n => (hmom (q n)).1) (fun n => (hmom (q n)).2)
  have he : (fun ω => (bridgePartition b W φ ε s T hT ν x y ω).toReal ^ (-p)) =ᵐ[P]
      (fun ω => z ω ^ (-p)) := by
    filter_upwards [hpos] with ω hω
    rw [← hω.2.2.2, ENNReal.toReal_ofReal hω.1.le]
  exact ⟨hpos.mono (fun _ h => ⟨h.2.1, h.2.2.1⟩), hf.2.1.congr he.symm,
    (integral_congr_ae he).trans_le hf.2.2⟩

end KPZInvariance
