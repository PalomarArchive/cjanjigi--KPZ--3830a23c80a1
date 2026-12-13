module

public import KPZInvariance.Mollified.PathKernels
public import KPZInvariance.Moments.BridgeProjectionAux
public import GaussianAnalysis.Concentration.PositiveMixture
public import PathLaws.Brownian.BridgeOccupation
public import GreensCDRP.GaussianAdapters.PlaneSeparability
public import GaussianAnalysis.WhiteNoise.Existence
public import GaussianAnalysis.Isonormal.HilbertBasis
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.BridgeNoiseCoordinates
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.ProjectedBridgeKernel
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.BridgePartition
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.BridgeOverlap
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.NoiseTestBorelSpace
public import KPZInvariance.Frozen.BI.K12aBridgeProjection.NoiseTestMeasurableSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- The overlap is the nonnegative, integrable time occupation of `Rε`;
[BI-4.3]. -/
theorem bridgeOverlap_eq_integral_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => φ.covariance ε
      (X.IccExtend T.2 v - Y.IccExtend T.2 v)) volume 0 T ∧
    bridgeOverlap φ ε s T X Y =
      ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε
        (X.IccExtend T.2 v - Y.IccExtend T.2 v) ∧
    0 ≤ bridgeOverlap φ ε s T X Y := by
  -- K2 gives the occupation identity, with the paths exchanged for this orientation.
  have h := pathKernel_contractions_provider φ ε s T Y X
  have heq : bridgeOverlap φ ε s T X Y =
      ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε
        (X.IccExtend T.2 v - Y.IccExtend T.2 v) := by
    rw [bridgeOverlap, real_inner_comm]
    exact h.2.2.1
  refine ⟨h.1, heq, ?_⟩
  -- Nonnegativity is pointwise nonnegativity of the mollifier covariance.
  rw [heq]
  exact intervalIntegral.integral_nonneg T.2
    (fun v _ => (φ.covariance_properties_provider ε).2.2.1 _)

/-- The fixed kernel bound also holds after orthogonal projection;
[BI-4.3]. This supplies the literal bounded
mixture premises for the general A7 concentration theorem in K12b. -/
theorem projectedBridgeKernel_measurable_bound_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) [FiniteDimensional ℝ K] :
    Measurable (projectedBridgeKernel φ ε s T K) ∧
    ∀ X, ‖projectedBridgeKernel φ ε s T K X‖ ≤
      Real.sqrt ((T : ℝ) * φ.covariance ε 0) := by
  -- Continuity of K2's kernel passes through the continuous orthogonal projection.
  have hk := (pathKernel_continuity_provider φ ε s T).2.2.1
  refine ⟨K.orthogonalProjectionOnto.continuous.measurable.comp hk.measurable, ?_⟩
  intro X
  -- Projection contracts the norm; the unprojected norm has the fixed Wick variance.
  have hn := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
  have hs : ‖pathKernel φ ε s T X‖ =
      Real.sqrt ((T : ℝ) * φ.covariance ε 0) := by
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  exact (K.norm_orthogonalProjectionOnto_apply_le _).trans hs.le

/-- The two-bridge exponential overlap bound and the `I exp(I)` bound,
[BI-4.3]. The displayed budgets depend only on `T,α`;
they are uniform in scale and common endpoints. P10B supplies them by
half-bridge domination, reversal and the line occupation bound. -/
theorem two_bridge_overlap_moments_provider (φ : GaussianAnalysis.RealMollifier)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (α : ℝ≥0)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    Integrable (fun p => Real.exp ((α : ℝ) * bridgeOverlap φ ε s T p.1 p.2))
      (μ.prod μ) ∧
    (∫ p, Real.exp ((α : ℝ) * bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ)) ≤
      Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) (2 * α) ∧
    Integrable (fun p => bridgeOverlap φ ε s T p.1 p.2 *
      Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
    (∫ p, bridgeOverlap φ ε s T p.1 p.2 *
      Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ)) ≤
      Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) 4 := by
  let V : ℝ → ℝ≥0 := fun z => ⟨φ.covariance ε z,
    (φ.covariance_properties_provider ε).2.2.1 z⟩
  have hV : Measurable V :=
    ((φ.covariance_properties_provider ε).1.continuous.measurable).subtype_mk
  have hmass : (∫⁻ z, (V z : ℝ≥0∞)) = 1 := by
    rw [lintegral_coe_eq_integral V (φ.covariance_properties_provider ε).2.2.2.2.1]
    change ENNReal.ofReal (∫ z, φ.covariance ε z) = 1
    rw [(φ.covariance_properties_provider ε).2.2.2.2.2.1]
    norm_num
  -- Identify P10B's nonnegative occupation with K2's covariance contraction.
  have hident (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ))
      (hf : PathLaws.potentialOccupation V
        (PathLaws.intervalPathOnNonnegTime (Y - X)) ≠ ⊤) :
      (PathLaws.potentialOccupation V
        (PathLaws.intervalPathOnNonnegTime (Y - X))).toReal =
          bridgeOverlap φ ε s T X Y := by
    have hp := (PathLaws.potentialOccupation_intervalPath_real_formula_provider
      V hV (Y - X)).2 hf
    have hi : (∫ v : Icc (0 : ℝ) (T : ℝ), (V ((Y - X) v) : ℝ)
        ∂(volume.comap (fun v : Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))) =
        ∫ v in (0 : ℝ)..(T : ℝ), φ.covariance ε
          (Y.IccExtend T.2 v - X.IccExtend T.2 v) := by
      calc
        _ = ∫ v : Icc (0 : ℝ) (T : ℝ), φ.covariance ε
            (Y.IccExtend T.2 v - X.IccExtend T.2 v)
            ∂(volume.comap (fun v : Icc (0 : ℝ) (T : ℝ) => (v : ℝ))) := by
          apply integral_congr_ae
          filter_upwards with v
          change φ.covariance ε (Y v - X v) = φ.covariance ε
            (Set.IccExtend T.2 Y (v : ℝ) - Set.IccExtend T.2 X (v : ℝ))
          rw [Set.IccExtend_of_mem T.2 Y v.2, Set.IccExtend_of_mem T.2 X v.2]
          rfl
        _ = ∫ v in Icc (0 : ℝ) (T : ℝ), φ.covariance ε
            (Y.IccExtend T.2 v - X.IccExtend T.2 v) :=
          integral_subtype_comap (μ := (volume : Measure ℝ))
            (s := Icc (0 : ℝ) (T : ℝ)) measurableSet_Icc
            (fun v => φ.covariance ε (Y.IccExtend T.2 v - X.IccExtend T.2 v))
        _ = _ := integral_Icc_eq_integral_Ioc.trans
          (intervalIntegral.integral_of_le T.2).symm
    rw [hp.2.1, hi, ENNReal.toReal_ofReal]
    · exact (pathKernel_contractions_provider φ ε s T X Y).2.2.1.symm
    · rw [← (pathKernel_contractions_provider φ ε s T X Y).2.2.1]
      exact (bridgeOverlap_eq_integral_provider φ ε s T X Y).2.2
  -- Half-bridge domination and reversal give the exponential budget.
  have he := PathLaws.two_brownianBridge_potentialOccupationExponential_le_provider
    ν.1 ν.2 T hT x y V hV hmass α
  have hm := PathLaws.two_brownianBridge_potentialOccupation_mul_exp_le_provider
    ν.1 ν.2 T hT x y V hV hmass
  have heq : (fun p => (PathLaws.potentialOccupation V
      (PathLaws.intervalPathOnNonnegTime (p.2 - p.1))).toReal) =ᵐ[
        (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _).prod
          (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _)]
      (fun p => bridgeOverlap φ ε s T p.1 p.2) :=
    he.1.mono (fun p hp => hident p.1 p.2 hp.2)
  have hexp := heq.fun_comp (fun u => Real.exp ((α : ℝ) * u))
  have hmul := heq.fun_comp (fun u => u * Real.exp u)
  exact ⟨he.2.2.1.congr hexp,
    (integral_congr_ae hexp).symm.trans_le he.2.2.2,
    hm.2.1.congr hmul, (integral_congr_ae hmul).symm.trans_le hm.2.2⟩

/-- The bridge partition and numerator `M` have the three Gaussian moment
identities of [BI-4.3]. Both witnesses are measurable
versions with integrable-section graphs; positivity and finiteness refer
to the literal extended partition as well as its scalar version. -/
theorem bridge_wick_moments_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let k := pathKernel φ ε s T
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    ∃ (z : Ω → ℝ) (M : Ω → Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
      GaussianAnalysis.IsWickMixture P Wb μ k z ∧
      GaussianAnalysis.IsWickVectorMixture P Wb μ k M ∧
      Measurable z ∧ Measurable M ∧
      (∀ᵐ ω ∂P, 0 < z ω ∧
        0 < bridgePartition b W φ ε s T hT ν x y ω ∧
        bridgePartition b W φ ε s T hT ν x y ω < ⊤ ∧
        ENNReal.ofReal (z ω) = bridgePartition b W φ ε s T hT ν x y ω) ∧
      Integrable z P ∧ MemLp z 2 P ∧
      Integrable M P ∧ MemLp M 2 P ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun p => Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
      Integrable (fun p => bridgeOverlap φ ε s T p.1 p.2 *
        Real.exp (bridgeOverlap φ ε s T p.1 p.2)) (μ.prod μ) ∧
      (∫ ω, z ω ∂P) = 1 ∧
      (∫ ω, z ω ^ 2 ∂P) =
        ∫ p, Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ) ∧
      (∫ ω, ‖M ω‖ ^ 2 ∂P) =
        ∫ p, bridgeOverlap φ ε s T p.1 p.2 *
          Real.exp (bridgeOverlap φ ε s T p.1 p.2) ∂(μ.prod μ) := by
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let k := pathKernel φ ε s T
  let Wb := GaussianAnalysis.basisSeriesRepresentative b W
  have hk : Measurable k := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
  have hw := GaussianAnalysis.isIsonormalProcess_basisSeriesRepresentative P W hW b
  have hj := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W
    (fun i => hW.1 (b i))
  let R := Real.sqrt ((T : ℝ) * φ.covariance ε 0)
  have hb (X) : ‖k X‖ ≤ R := by
    have hn := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
    dsimp [R, k]
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  -- A5 supplies the scalar and vector Gaussian moment identities.
  obtain ⟨z, hz, hzi, hzL, hzs, hoi, hzmean, hzsq⟩ :=
    GaussianAnalysis.integral_wick_mixture_and_sq_provider P Wb hw hj μ k hk
      R (Real.sqrt_nonneg _) hb
  obtain ⟨M, hM, hMi, hML, hMs, hovi, hMsq⟩ :=
    GaussianAnalysis.integral_norm_sq_wick_vector_mixture_provider P Wb hw hj μ k hk
      R (Real.sqrt_nonneg _) hb
  -- Choose measurable versions; the guarded graphs preserve all the identities.
  let z' := hzi.aestronglyMeasurable.mk z
  let M' := hMi.aestronglyMeasurable.mk M
  have ez : z =ᵐ[P] z' := hzi.aestronglyMeasurable.ae_eq_mk
  have eM : M =ᵐ[P] M' := hMi.aestronglyMeasurable.ae_eq_mk
  have ezs := ez.fun_comp (fun u => u ^ 2)
  have eMs := eM.fun_comp (fun u => ‖u‖ ^ 2)
  refine ⟨z', M', ?_, ?_, hzi.aestronglyMeasurable.measurable_mk,
    hMi.aestronglyMeasurable.measurable_mk, ?_, hzi.congr ez, hzL.ae_eq ez,
    hMi.congr eM, hML.ae_eq eM, hzs.congr ezs, hMs.congr eMs,
    hoi, hovi, (integral_congr_ae ez).symm.trans hzmean,
    (integral_congr_ae ezs).symm.trans hzsq,
    (integral_congr_ae eMs).symm.trans hMsq⟩
  · filter_upwards [hz, ez] with ω hω eω
    exact ⟨hω.1, eω.symm.trans hω.2⟩
  · filter_upwards [hM, eM] with ω hω eω
    exact ⟨hω.1, eω.symm.trans hω.2⟩
  · filter_upwards [hz, ez] with ω hω eω
    have hp : 0 < z' ω := by
      rw [← eω, hω.2]
      exact integral_exp_pos hω.1
    have hext : ENNReal.ofReal (z' ω) = bridgePartition b W φ ε s T hT ν x y ω := by
      rw [← eω, hω.2]
      exact ofReal_integral_eq_lintegral_ofReal hω.1
        (ae_of_all _ fun _ => (Real.exp_pos _).le)
    exact ⟨hp, hext ▸ ENNReal.ofReal_pos.mpr hp,
      hext ▸ ENNReal.ofReal_lt_top, hext⟩

/-- The finite-coordinate partition and gradient are the scalar conditional
expectation and the projected Hilbert conditional expectation, respectively;
[BI-4.3]. The last two inequalities use L² contraction.
No sign claim is made about projected individual overlaps. -/
theorem bridge_projection_identities_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw) (x y : ℝ)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let k := pathKernel φ ε s T
    let Wb := GaussianAnalysis.basisSeriesRepresentative b W
    let Bm := bridgeNoiseCoordinates Wb K n e
    ∃ (z : Ω → ℝ) (M : Ω → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (zm : K → ℝ),
      GaussianAnalysis.IsWickMixture P Wb μ k z ∧
      GaussianAnalysis.IsWickVectorMixture P Wb μ k M ∧
      GaussianAnalysis.IsGaussianExponentialMixture μ
        (projectedBridgeKernel φ ε s T K) zm ∧
      HasLaw Bm (stdGaussian K) P ∧
      (∀ q : K, Integrable (fun X =>
        Real.exp (inner ℝ (projectedBridgeKernel φ ε s T K X) q -
          ‖projectedBridgeKernel φ ε s T K X‖ ^ 2 / 2) •
            projectedBridgeKernel φ ε s T K X) μ ∧
        HasGradientAt zm (∫ X,
          Real.exp (inner ℝ (projectedBridgeKernel φ ε s T K X) q -
            ‖projectedBridgeKernel φ ε s T K X‖ ^ 2 / 2) •
              projectedBridgeKernel φ ε s T K X ∂μ) q) ∧
      Integrable z P ∧ MemLp z 2 P ∧
      Integrable M P ∧ MemLp M 2 P ∧
      MemLp (fun ω => zm (Bm ω)) 2 P ∧
      MemLp (fun ω => gradient zm (Bm ω)) 2 P ∧
      P[z | GaussianAnalysis.gaussianCoordinateSigma Wb
        (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] =ᵐ[P] (fun ω => zm (Bm ω)) ∧
      (fun ω => K.starProjection (P[M | GaussianAnalysis.gaussianCoordinateSigma Wb
        (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] ω)) =ᵐ[P]
        (fun ω => ((gradient zm (Bm ω) : K) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => zm (Bm ω) ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun ω => ‖gradient zm (Bm ω)‖ ^ 2) P ∧
      (∫ ω, zm (Bm ω) ^ 2 ∂P) ≤ ∫ ω, z ω ^ 2 ∂P ∧
      (∫ ω, ‖gradient zm (Bm ω)‖ ^ 2 ∂P) ≤ ∫ ω, ‖M ω‖ ^ 2 ∂P := by
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let k := pathKernel φ ε s T
  let Wb := GaussianAnalysis.basisSeriesRepresentative b W
  let Bm := bridgeNoiseCoordinates Wb K n e
  let kp := projectedBridgeKernel φ ε s T K
  let R := Real.sqrt ((T : ℝ) * φ.covariance ε 0)
  have hk : Measurable k := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
  have hkp := projectedBridgeKernel_measurable_bound_provider φ ε s T K
  have hw := GaussianAnalysis.isIsonormalProcess_basisSeriesRepresentative P W hW b
  have hj := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W
    (fun i => hW.1 (b i))
  have hb (X) : ‖k X‖ ≤ R := by
    have hn := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
    dsimp [R, k]
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  -- Obtain the unprojected scalar and vector moments first.
  obtain ⟨z, M, hz, hM, _, _, _, hzi, hzL, hMi, hML, hzs, hMs, _, _, _, _, _⟩ :=
    bridge_wick_moments_provider P W hW b φ ε s T hT ν x y
  -- A7 supplies the literal all-coordinate mixture and its derivatives.
  obtain ⟨zm, hzm, _, hs, _, _⟩ :=
    GaussianAnalysis.exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider
      μ kp hkp.1 R (Real.sqrt_nonneg _) hkp.2
  have hg (q : K) := GaussianAnalysis.hasGradientAt_gaussianExponentialMixture_provider
    μ kp hkp.1 R (Real.sqrt_nonneg _) hkp.2 zm hzm q
  have hs1 : ContDiff ℝ 1 zm := hs.of_le (by simp)
  have hgc : Continuous (gradient zm) :=
    (toDual ℝ K).symm.continuous.comp (hs1.continuous_fderiv one_ne_zero)
  have hB : Measurable Bm := Finset.measurable_sum _ fun i _ =>
    (hw.1 (e i)).smul_const (e i)
  have hl : HasLaw Bm (stdGaussian K) P := GaussianAnalysis.finiteNoiseCoordinates_hasLaw P Wb hw K n e
  -- A5 conditions the Wick mixtures by projecting their tests.
  obtain ⟨z0, zp, M0, Mp, hz0, hzp, hM0, hMp, _, _, _, _, hcz, hcM⟩ :=
    GaussianAnalysis.condExp_wick_mixtures_starProjection_provider P Wb hw hj
      μ k hk R (Real.sqrt_nonneg _) hb K n e
  have ez : z =ᵐ[P] z0 := by
    filter_upwards [hz, hz0] with ω ha hb
    exact ha.2.trans hb.2.symm
  have eM : M =ᵐ[P] M0 := by
    filter_upwards [hM, hM0] with ω ha hb
    exact ha.2.trans hb.2.symm
  have hscalar := GaussianAnalysis.projected_mixture_scalar_coordinate_graph
    P Wb hw hj μ k hk K n e zm hzm zp hzp
  have hvector := GaussianAnalysis.projected_mixture_vector_coordinate_graph
    P Wb hw hj μ k hk K n e R (Real.sqrt_nonneg _) hkp.2 zm hzm Mp hMp
  have hcz' : P[z | GaussianAnalysis.gaussianCoordinateSigma Wb
      (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] =ᵐ[P]
      (fun ω => zm (Bm ω)) :=
    (condExp_congr_ae ez).trans (hcz.trans hscalar)
  have hcM' : (fun ω => K.starProjection (P[M |
      GaussianAnalysis.gaussianCoordinateSigma Wb
        (fun i => (e i : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))] ω)) =ᵐ[P]
      (fun ω => ((gradient zm (Bm ω) : K) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) :=
    ((condExp_congr_ae eM).fun_comp K.starProjection).trans (hcM.trans hvector)
  -- Contract the specified scalar and vector versions through their identities.
  have hscalarL := GaussianAnalysis.condExp_l2_contraction P _
    z (fun ω => zm (Bm ω)) hzL hcz'
  have hvectorL := GaussianAnalysis.starProjection_condExp_l2_contraction P _ K
    M (fun ω => ↑(gradient zm (Bm ω))) hML hcM'
  have hgLm : MemLp (fun ω => gradient zm (Bm ω)) 2 P :=
    hvectorL.1.of_le (hgc.measurable.comp hB).aestronglyMeasurable
      (ae_of_all _ fun _ => le_rfl)
  refine ⟨z, M, zm, hz, hM, hzm, hl, fun q => ⟨(hg q).1, (hg q).2.1⟩,
    hzi, hzL, hMi, hML, hscalarL.1, hgLm, hcz', hcM', hzs, hscalarL.2.1,
    hMs, ?_, hscalarL.2.2, ?_⟩
  · simpa only [Submodule.norm_coe] using hvectorL.2.1
  · simpa only [Submodule.norm_coe] using hvectorL.2.2

/-- The finite-dimensional mixture budgets used by K12b are chosen before
scale, endpoints and dimension; [BI-4.3]. Mean one, positivity,
smoothness and the literal all-coordinate graph accompany both second-moment
bounds. Together with the preceding kernel bound these supply A7's premises. -/
theorem bridge_projected_uniform_moments_provider (φ : GaussianAnalysis.RealMollifier)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∃ C2 Cgrad : ℝ, 0 < C2 ∧ 0 ≤ Cgrad ∧
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw)
        (x y : ℝ) (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        [FiniteDimensional ℝ K],
      ∃ zm : K → ℝ,
        GaussianAnalysis.IsGaussianExponentialMixture
          (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          (projectedBridgeKernel φ ε s T K) zm ∧
        (∀ q, 0 < zm q) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zm ∧
        Integrable zm (stdGaussian K) ∧ MemLp zm 2 (stdGaussian K) ∧
        MemLp (gradient zm) 2 (stdGaussian K) ∧
        Integrable (fun q => zm q ^ 2) (stdGaussian K) ∧
        Integrable (fun q => ‖gradient zm q‖ ^ 2) (stdGaussian K) ∧
        (∫ q, zm q ∂stdGaussian K) = 1 ∧
        (∫ q, zm q ^ 2 ∂stdGaussian K) ≤ C2 ∧
        (∫ q, ‖gradient zm q‖ ^ 2 ∂stdGaussian K) ≤ Cgrad := by
  classical
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  -- Fix the two occupation budgets before scale, endpoints and dimension.
  let C2 := Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) 2
  let Cgrad := Real.sqrt 2 * PathLaws.occupationExponentialBound (T / 2) 4
  have hC2 : 0 < C2 := by
    dsimp [C2]
    unfold PathLaws.occupationExponentialBound
    positivity
  have hCgrad : 0 ≤ Cgrad := by
    dsimp [Cgrad]
    unfold PathLaws.occupationExponentialBound
    positivity
  refine ⟨C2, Cgrad, hC2, hCgrad, ?_⟩
  intro ε _ s ν x y K _
  -- Realize a white noise solely to transfer the conditional L² budgets.
  obtain ⟨Ω, mΩ, P, W, hP, hW⟩ :=
    GaussianAnalysis.exists_isWhiteNoise.{0} (volume : Measure (ℝ × ℝ))
  let := mΩ
  let := hP
  obtain ⟨ι, hι, ⟨b⟩⟩ := GaussianAnalysis.exists_countable_hilbertBasis
    (H := Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
  let := hι
  let := Encodable.ofCountable ι
  let n := Module.finrank ℝ K
  let e := stdOrthonormalBasis ℝ K
  let μ := (PathLaws.brownianBridgeLaw hT x y ν.1 :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let kp := projectedBridgeKernel φ ε s T K
  let Bm := bridgeNoiseCoordinates (GaussianAnalysis.basisSeriesRepresentative b W) K n e
  obtain ⟨z, M, zm, hz, hM, hzm, hl, _, _, _, _, _, hzLm, hgLm, _, _,
    hzs, _, hMs, _, hzb, hgb⟩ :=
    bridge_projection_identities_provider P W hW b φ ε s T hT ν x y K n e
  -- The all-coordinate graph identifies the positive smooth A7 mixture uniquely.
  have hkp := projectedBridgeKernel_measurable_bound_provider φ ε s T K
  let R := Real.sqrt ((T : ℝ) * φ.covariance ε 0)
  obtain ⟨zm0, hzm0, hpos0, hs0, _, _⟩ :=
    GaussianAnalysis.exists_gaussianExponentialMixture_pos_contDiff_convexOn_provider
      μ kp hkp.1 R (Real.sqrt_nonneg _) hkp.2
  have he : zm = zm0 := funext fun q => (hzm q).2.trans (hzm0 q).2.symm
  have hpos : ∀ q, 0 < zm q := he.symm ▸ hpos0
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zm := he.symm ▸ hs0
  have hs1 : ContDiff ℝ 1 zm := hs.of_le (by simp)
  have hgc : Continuous (gradient zm) :=
    (toDual ℝ K).symm.continuous.comp (hs1.continuous_fderiv one_ne_zero)
  -- Transport L² membership along the standard Gaussian coordinate law.
  have hzL : MemLp zm 2 (stdGaussian K) := by
    rw [← hl.map_eq]
    exact (memLp_map_measure_iff hs.continuous.measurable.aestronglyMeasurable
      hl.aemeasurable).2 hzLm
  have hgL : MemLp (gradient zm) 2 (stdGaussian K) := by
    rw [← hl.map_eq]
    exact (memLp_map_measure_iff hgc.measurable.aestronglyMeasurable
      hl.aemeasurable).2 hgLm
  have hzsq := hzL.integrable_sq
  have hgsq := hgL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  -- Mean one follows from the same Gaussian exponential formula on K.
  obtain ⟨zs, hzsgraph, _, _, _, _, hsmean, _⟩ :=
    GaussianAnalysis.integral_wick_mixture_and_sq_provider (stdGaussian K)
      (fun h q : K => inner ℝ h q) (GaussianAnalysis.isIsonormalProcess_inner_stdGaussian (E := K))
      (measurable_fst.inner measurable_snd) μ kp hkp.1 R (Real.sqrt_nonneg _) hkp.2
  have es : zs =ᵐ[stdGaussian K] zm := by
    filter_upwards [hzsgraph] with q hq
    exact hq.2.trans (hzm q).2.symm
  have hmean : (∫ q, zm q ∂stdGaussian K) = 1 :=
    (integral_congr_ae es).symm.trans hsmean
  -- Identify the original moments and apply the two-bridge occupation budgets.
  obtain ⟨z0, M0, hz0, hM0, _, _, _, _, _, _, _, _, _, _, _, _, hz0sq, hM0sq⟩ :=
    bridge_wick_moments_provider P W hW b φ ε s T hT ν x y
  have ez : z =ᵐ[P] z0 := by
    filter_upwards [hz, hz0] with ω ha hb
    exact ha.2.trans hb.2.symm
  have eM : M =ᵐ[P] M0 := by
    filter_upwards [hM, hM0] with ω ha hb
    exact ha.2.trans hb.2.symm
  have hb := two_bridge_overlap_moments_provider φ T hT 1 ε s ν x y
  have hzbudget : (∫ ω, z ω ^ 2 ∂P) ≤ C2 := by
    have hbudget : (∫ ω, z0 ω ^ 2 ∂P) ≤ C2 := by
      rw [hz0sq]
      simpa only [NNReal.coe_one, one_mul, mul_one] using hb.2.1
    exact (integral_congr_ae (ez.fun_comp (fun u => u ^ 2))).trans_le hbudget
  have hgbudget : (∫ ω, ‖M ω‖ ^ 2 ∂P) ≤ Cgrad := by
    have hbudget : (∫ ω, ‖M0 ω‖ ^ 2 ∂P) ≤ Cgrad := by
      rw [hM0sq]
      exact hb.2.2.2
    exact (integral_congr_ae (eM.fun_comp (fun u => ‖u‖ ^ 2))).trans_le hbudget
  refine ⟨zm, hzm, hpos, hs, hzL.integrable (by norm_num), hzL, hgL, hzsq, hgsq,
    hmean, ?_, ?_⟩
  · have heq := hl.integral_comp hzsq.aestronglyMeasurable
    exact heq ▸ hzb.trans hzbudget
  · have heq := hl.integral_comp hgsq.aestronglyMeasurable
    exact heq ▸ hgb.trans hgbudget

end KPZInvariance
